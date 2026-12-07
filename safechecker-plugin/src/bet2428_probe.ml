(* BET-2428's probe: see bet2428_probe.mli, and bench/PROBE.md for the lines it prints (format 4).
   Each field's unit and source is in PROBE.md; this file follows its tables in their order. *)

let on = match Sys.getenv_opt "BET2428_PROBE" with Some "1" -> true | _ -> false

(* Probe errors stay inside the probe.  Critical runtime and control exceptions, those that
   [CErrors.noncritical] rejects, propagate with their backtrace.  [observing] is true while a
   hook or a line runs: the GC alarm writes nothing then, so that its line can neither take a
   [seq] out of order nor be written inside another line; it tries again at the end of the next
   major cycle.  The census observer's update does not set it (see [pf_pending]). *)
let observing = ref false

let observe f =
  let previous = !observing in
  observing := true;
  match f () with
  | () -> observing := previous
  | exception e when CErrors.noncritical e -> observing := previous
  | exception e ->
    let bt = Printexc.get_raw_backtrace () in
    observing := previous;
    Printexc.raise_with_backtrace e bt

(* The clocks of PROBE.md: wall is [Tm_util.time]'s clock; CPU is the process's user plus
   system seconds. *)
let wall () = Unix.gettimeofday ()
let cpu () = Sys.time ()

(* ---------------------------------------------------------------- the line writer *)

(* The [seq] of the next line. *)
let seq = ref 0

let add_json_string b s =
  Buffer.add_char b '"';
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | c when Char.code c < 0x20 -> Printf.bprintf b "\\u%04x" (Char.code c)
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"'

(* A JSON value being made: [first] is true until the innermost open object or list has a
   member. *)
type w = { b : Buffer.t; mutable first : bool }

let sep w = if w.first then w.first <- false else Buffer.add_char w.b ','
let key w k = sep w; add_json_string w.b k; Buffer.add_char w.b ':'

let obj w f =
  Buffer.add_char w.b '{'; w.first <- true; f (); Buffer.add_char w.b '}'; w.first <- false

let list w items f =
  Buffer.add_char w.b '['; w.first <- true;
  List.iter (fun x -> sep w; f x) items;
  Buffer.add_char w.b ']'; w.first <- false

let f_str w k v = key w k; add_json_string w.b v
let f_int w k v = key w k; Buffer.add_string w.b (string_of_int v)
let f_secs w k v = key w k; Printf.bprintf w.b "%.6f" v
let f_words w k v = key w k; Printf.bprintf w.b "%.0f" v
let f_bool w k v = key w k; Buffer.add_string w.b (if v then "true" else "false")
let f_null w k = key w k; Buffer.add_string w.b "null"
let f_obj w k f = key w k; obj w f

(* One line: the prefix, then [{"ev", "seq", "t", <fields>}], written in one [output_string] and
   flushed.  The line takes its [seq] first: a noncritical exception while it is made or written,
   from [fields] or from the write, loses the line and keeps its [seq], so the reader sees a
   gap. *)
let line ~t ev fields =
  observe (fun () ->
  let current_seq = !seq in
  incr seq;
  let w = { b = Buffer.create 512; first = true } in
  Buffer.add_string w.b "BET2428-PROBE ";
  obj w (fun () -> f_str w "ev" ev; f_int w "seq" current_seq; f_secs w "t" t; fields w);
  Buffer.add_char w.b '\n';
  output_string stderr (Buffer.contents w.b); flush stderr)

(* ---------------------------------------------------------------- what the lines read *)

let kn_name kn = Caml_bytestring.caml_string_of_bytestring (Kernames.string_of_kername kn)

let int_of_nat n =
  let rec go acc = function Datatypes.O -> acc | Datatypes.S m -> go (acc + 1) m in
  go 0 n

(* [BinNums.positive] and [BinNums.coq_N] as the extraction writes them (pCUICCallByNeedEta.ml's
   [cbn_steps]). *)
let rec int_of_positive = function
  | BinNums.Coq_xH -> 1
  | BinNums.Coq_xO p -> 2 * int_of_positive p
  | BinNums.Coq_xI p -> (2 * int_of_positive p) + 1

let int_of_n = function BinNums.N0 -> 0 | BinNums.Npos p -> int_of_positive p

let all_digits s = s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s

(* A line of /proc/self/status against the field [name]: [`Other] when it is another field,
   [`Kb n] for "<name>:<blanks><n> kB", [`Bad] for another form of that field. *)
let kb_field name l =
  let p = name ^ ":" in
  let n = String.length p in
  if String.length l < n || not (String.equal (String.sub l 0 n) p) then `Other
  else
    let rest = String.trim (String.sub l n (String.length l - n)) in
    let m = String.length rest in
    if m > 3 && String.equal (String.sub rest (m - 3) 3) " kB"
       && all_digits (String.sub rest 0 (m - 3))
    then `Kb (int_of_string (String.sub rest 0 (m - 3)))
    else `Bad

type proc = { rss : int; hwm : int; stk : int }

(* VmRSS, VmHWM and VmStk, or why they could not be read. *)
let read_proc () =
  match open_in "/proc/self/status" with
  | exception Sys_error m -> Error m
  | ic ->
    let rss = ref None and hwm = ref None and stk = ref None and bad = ref None in
    let fields = [ ("VmRSS", rss); ("VmHWM", hwm); ("VmStk", stk) ] in
    let see l =
      List.iter
        (fun (name, r) ->
          match kb_field name l with
          | `Other -> ()
          | `Kb v -> r := Some v
          | `Bad -> if !bad = None then bad := Some (Printf.sprintf "unexpected line %S" l))
        fields
    in
    let read_error =
      Fun.protect ~finally:(fun () -> close_in_noerr ic) @@ fun () ->
      try while true do see (input_line ic) done; None with
      | End_of_file -> None
      | Sys_error m -> Some m
    in
    match read_error, !bad, !rss, !hwm, !stk with
    | Some m, _, _, _, _ | None, Some m, _, _, _ -> Error ("/proc/self/status: " ^ m)
    | None, None, Some rss, Some hwm, Some stk -> Ok { rss; hwm; stk }
    | None, None, _, _, _ ->
      let missing = List.filter_map (fun (name, r) -> if !r = None then Some name else None) fields in
      Error ("/proc/self/status has no " ^ String.concat ", " missing)

let add_proc w =
  match read_proc () with
  | Ok p ->
    f_int w "vm_rss_kb" p.rss; f_int w "vm_hwm_kb" p.hwm; f_int w "vm_stk_kb" p.stk;
    f_null w "proc_error"
  | Error m ->
    f_null w "vm_rss_kb"; f_null w "vm_hwm_kb"; f_null w "vm_stk_kb"; f_str w "proc_error" m

(* ---------------------------------------------------------------- the counts *)

module KnTbl = Hashtbl.Make (struct
  type t = Kernames.kername
  let equal a b = a == b || a = b
  let hash = Hashtbl.hash
end)

(* The places of a stuck head ([by]), by index: 0 the machine, 1 to 4 the reducer. *)
let places =
  [| "machine"; "reducer-axiom"; "reducer-prim-partial"; "reducer-prim-no-denotation";
     "reducer-prim-not-literal" |]

let stage_names = [| "syntactic"; "machine"; "oracle" |]
let answer_names = [| "CbnYes"; "CbnNoRule"; "CbnFail" |]

(* The counts of one declaration, or of the time no declaration is open. *)
type acc = {
  stuck : int array KnTbl.t;  (* a constant's counts, by place *)
  mutable last : (Kernames.kername * int array) option;  (* the last constant counted *)
  mutable n : int;
  dec_n : int array;  (* by deciding stage *)
  dec_s : float array;
  stage_s : float array;  (* by stage *)
  mutable refused : int;
  mutable refused_fuel : int;
  mutable runs : int;
  answers : int array;  (* by [answer_names] *)
  mutable why : (string * int ref) list;
  mutable steps_sum : int;
  mutable steps_max : int;  (* -1 while no run's steps are known *)
  mutable steps_unknown : int;
  longest_s : float array;  (* one cell *)
  mutable longest_stage : int;  (* -1 while no conversion is counted *)
}

let new_acc () = {
  stuck = KnTbl.create 64; last = None; n = 0;
  dec_n = Array.make 3 0; dec_s = Array.make 3 0.0; stage_s = Array.make 3 0.0;
  refused = 0; refused_fuel = 0; runs = 0; answers = Array.make 3 0; why = [];
  steps_sum = 0; steps_max = -1; steps_unknown = 0;
  longest_s = Array.make 1 0.0; longest_stage = -1;
}

let reset a =
  KnTbl.reset a.stuck; a.last <- None; a.n <- 0;
  Array.fill a.dec_n 0 3 0; Array.fill a.dec_s 0 3 0.0; Array.fill a.stage_s 0 3 0.0;
  a.refused <- 0; a.refused_fuel <- 0; a.runs <- 0; Array.fill a.answers 0 3 0; a.why <- [];
  a.steps_sum <- 0; a.steps_max <- -1; a.steps_unknown <- 0;
  a.longest_s.(0) <- 0.0; a.longest_stage <- -1

let decl_acc = new_acc ()
let outside_acc = new_acc ()

type step = Check_fresh | Make_abstract_env_ext | Check_wf_decl | Check_prim_op_decl

let step_name = function
  | Check_fresh -> "check_fresh"
  | Make_abstract_env_ext -> "make_abstract_env_ext"
  | Check_wf_decl -> "check_wf_decl"
  | Check_prim_op_decl -> "check_prim_op_decl"

type decl = {
  name : string;
  pos : int;
  t0 : float;
  c0 : float;
  gc0 : Gc.stat;
  mutable fresh_t : float;  (* nan until check_fresh returns *)
  mutable step : step;
}

let cur_decl : decl option ref = ref None

let in_decl () = match !cur_decl with Some _ -> true | None -> false

let cur_acc () = match !cur_decl with Some _ -> decl_acc | None -> outside_acc

let stuck_add a place kn =
  match a.last with
  | Some (k, counts) when k == kn -> counts.(place) <- counts.(place) + 1
  | _ ->
    let counts =
      match KnTbl.find_opt a.stuck kn with
      | Some counts -> counts
      | None -> let counts = Array.make (Array.length places) 0 in KnTbl.add a.stuck kn counts; counts
    in
    counts.(place) <- counts.(place) + 1;
    a.last <- Some (kn, counts)

let add_stuck w k a =
  let entries =
    KnTbl.fold
      (fun kn counts l ->
        let name = kn_name kn in
        let l = ref l in
        Array.iteri (fun i n -> if n > 0 then l := (name, places.(i), n) :: !l) counts;
        !l)
      a.stuck []
  in
  let order (n1, p1, c1) (n2, p2, c2) =
    match Int.compare c2 c1 with
    | 0 -> (match String.compare n1 n2 with 0 -> String.compare p1 p2 | c -> c)
    | c -> c
  in
  key w k;
  list w (List.sort order entries) (fun (name, by, n) ->
      obj w (fun () -> f_str w "name" name; f_str w "by" by; f_int w "n" n))

let add_conv w k a =
  f_obj w k @@ fun () ->
  f_int w "n" a.n;
  f_obj w "decided" (fun () ->
      Array.iteri
        (fun i name -> f_obj w name (fun () -> f_int w "n" a.dec_n.(i); f_secs w "s" a.dec_s.(i)))
        stage_names);
  f_int w "refused" a.refused;
  f_int w "refused_fuel" a.refused_fuel;
  f_obj w "stage_s" (fun () -> Array.iteri (fun i name -> f_secs w name a.stage_s.(i)) stage_names);
  f_obj w "machine" (fun () ->
      f_int w "runs" a.runs;
      f_obj w "answers" (fun () ->
          Array.iteri (fun i name -> f_int w name a.answers.(i)) answer_names);
      f_obj w "why" (fun () ->
          List.iter (fun (name, n) -> f_int w name !n)
            (List.sort (fun (x, _) (y, _) -> String.compare x y) a.why));
      f_int w "steps_sum" a.steps_sum;
      if a.steps_max < 0 then f_null w "steps_max" else f_int w "steps_max" a.steps_max;
      f_int w "steps_unknown" a.steps_unknown);
  if a.longest_stage < 0 then f_null w "longest"
  else
    f_obj w "longest" (fun () ->
        f_secs w "s" a.longest_s.(0); f_str w "stage" stage_names.(a.longest_stage))

let add_decl_ref w =
  match !cur_decl with
  | Some d -> f_str w "decl" d.name; f_int w "pos" d.pos
  | None -> f_null w "decl"; f_null w "pos"

let head_obj w k t =
  let rec head = function PCUICAst.Coq_tApp (f, _) -> head f | t -> t in
  f_obj w k @@ fun () ->
  match head t with
  | PCUICAst.Coq_tRel _ -> f_str w "kind" "tRel"
  | PCUICAst.Coq_tVar _ -> f_str w "kind" "tVar"
  | PCUICAst.Coq_tEvar _ -> f_str w "kind" "tEvar"
  | PCUICAst.Coq_tSort _ -> f_str w "kind" "tSort"
  | PCUICAst.Coq_tProd _ -> f_str w "kind" "tProd"
  | PCUICAst.Coq_tLambda _ -> f_str w "kind" "tLambda"
  | PCUICAst.Coq_tLetIn _ -> f_str w "kind" "tLetIn"
  | PCUICAst.Coq_tApp _ -> f_str w "kind" "tApp"
  | PCUICAst.Coq_tConst (kn, _) -> f_str w "kind" "tConst"; f_str w "name" (kn_name kn)
  | PCUICAst.Coq_tInd (ind, _) ->
    f_str w "kind" "tInd";
    f_str w "name" (kn_name ind.Kernames.inductive_mind);
    f_int w "index" (int_of_nat ind.Kernames.inductive_ind)
  | PCUICAst.Coq_tConstruct (ind, n, _) ->
    f_str w "kind" "tConstruct";
    f_str w "name" (kn_name ind.Kernames.inductive_mind);
    f_int w "index" (int_of_nat ind.Kernames.inductive_ind);
    f_int w "ctor" (int_of_nat n)
  | PCUICAst.Coq_tCase _ -> f_str w "kind" "tCase"
  | PCUICAst.Coq_tProj _ -> f_str w "kind" "tProj"
  | PCUICAst.Coq_tFix _ -> f_str w "kind" "tFix"
  | PCUICAst.Coq_tCoFix _ -> f_str w "kind" "tCoFix"
  | PCUICAst.Coq_tPrim _ -> f_str w "kind" "tPrim"

(* ---------------------------------------------------------------- phases and the GC alarm *)

(* The open phases, innermost first. *)
let phases : string list ref = ref []

let alarm : Gc.alarm option ref = ref None

(* The wall time of the last [gc] line, or of the alarm's creation. *)
let last_gc = Array.make 1 0.0

(* The running conversion: its start and its current stage's start (wall), the seconds of its
   stages so far, and its stage (-1: none running). *)
let conv_times = Array.make 2 0.0
let conv_stage_dur = Array.make 3 0.0
let conv_stage = ref (-1)

(* The machine steps of the running conversion: the hook in [cbn_tick] adds one for each step
   it allows, and [conv_begin] sets it to 0. *)
let machine_ticks = ref 0

(* The machine's answer in the running conversion: [m_ran] is false until [cbn_run] answers. *)
let m_ran = ref false
let m_answer = ref ""
let m_why = ref ""
let m_steps = ref (-1)

(* The two terms of the running conversion, for the heads of the [gc] line; [no_term] when none
   runs, so that the probe keeps no term alive after its conversion. *)
let no_term = PCUICAst.Coq_tRel Datatypes.O
let conv_lhs = ref no_term
let conv_rhs = ref no_term

(* ---------------------------------------------------------------- the pre-force census *)

(* PROBE.md, "The pre-force census".  The observer [bet2428_preforce_observe], which
   probe_patch.py writes into pCUICCallByNeedEta.ml, classifies one visit and calls
   [preforce_pair], [preforce_susp] or [preforce_failed]; this part keeps the counts.  It keeps
   only integers and booleans: no heap, term, code, environment, address or root. *)

let preforce_env_limit = 256
let preforce_counter_max = max_int

type preforce_cell = Susp | Done | Busy | Fwd | Missing

type preforce_class =
  | Shape_mismatch
  | Unknown_code
  | Free_same_id
  | Unknown_environment
  | Invalid_environment
  | Inspection_limit

type preforce_scope = Conversion | Declaration | Outside

let cell_names = [| "susp"; "done"; "busy"; "fwd"; "missing" |]

let class_names =
  [| "shape_mismatch"; "unknown_code"; "free_same_id"; "unknown_environment";
     "invalid_environment"; "inspection_limit" |]

let cell_index = function Susp -> 0 | Done -> 1 | Busy -> 2 | Fwd -> 3 | Missing -> 4

let class_index = function
  | Shape_mismatch -> 0
  | Unknown_code -> 1
  | Free_same_id -> 2
  | Unknown_environment -> 3
  | Invalid_environment -> 4
  | Inspection_limit -> 5

(* The counts of one scope, by index: [i_visits], then the 25 cell pairs (left, right) at
   [i_pair left right], then the six classes at [i_class c], then [i_faults].  [count_keys]
   names each index by its key in the wire object. *)
let n_cells = Array.length cell_names
let i_visits = 0
let i_pair l r = 1 + (n_cells * l) + r
let i_class c = 1 + (n_cells * n_cells) + c
let i_faults = i_class (Array.length class_names)
let n_counts = i_faults + 1

let count_keys =
  Array.concat
    [ [| "visits" |];
      Array.init (n_cells * n_cells) (fun i ->
          cell_names.(i / n_cells) ^ "/" ^ cell_names.(i mod n_cells));
      class_names;
      [| "faults" |] ]

type counts = { c : int array; mutable overflow : bool }

let new_counts () = { c = Array.make n_counts 0; overflow = false }
let reset_counts p = Array.fill p.c 0 n_counts 0; p.overflow <- false

(* The running conversion's counts (reset by [conv_begin]), the open declaration's (reset by
   [decl_start]) and those of the time no declaration is open (reset when a [checking] phase
   starts). *)
let pf_conversion = new_counts ()
let pf_declaration = new_counts ()
let pf_outside = new_counts ()

(* True from [preforce_enter] until the observer's counts are added: a snapshot taken then (a
   [gc] line from an alarm during the observer's update) prints no counts. *)
let pf_pending = ref false

(* The conversions begun in the open declaration, and outside one since the [checking] phase
   started; [conv_index] is the running or last conversion's number (0: none yet). *)
let decl_conversions = ref 0
let outside_conversions = ref 0
let conv_index = ref 0

(* A count reaches [preforce_counter_max] at most: one more sets [overflow] and keeps it. *)
let bump p i =
  let v = p.c.(i) in
  if v >= preforce_counter_max then p.overflow <- true else p.c.(i) <- v + 1

(* Count [i] of each scope a visit counts in now: the running conversion's, and the open
   declaration's or, with none open, the outside one. *)
let bump_scopes i =
  if !conv_stage >= 0 then bump pf_conversion i;
  match !cur_decl with Some _ -> bump pf_declaration i | None -> bump pf_outside i

let preforce_enter () = pf_pending := true

let preforce_pair l r =
  bump_scopes i_visits;
  bump_scopes (i_pair (cell_index l) (cell_index r));
  pf_pending := false

let preforce_susp cls =
  bump_scopes i_visits;
  bump_scopes (i_pair 0 0);
  bump_scopes (i_class (class_index cls));
  pf_pending := false

let preforce_failed e =
  let bt = Printexc.get_raw_backtrace () in
  bump_scopes i_visits;
  bump_scopes i_faults;
  pf_pending := false;
  if not (CErrors.noncritical e) then Printexc.raise_with_backtrace e bt

let preforce_set scope k v =
  let p =
    match scope with
    | Conversion -> pf_conversion
    | Declaration -> pf_declaration
    | Outside -> pf_outside
  in
  let rec find i =
    if i = n_counts then invalid_arg ("Bet2428_probe.preforce_set: no count " ^ k)
    else if String.equal count_keys.(i) k then p.c.(i) <- v
    else find (i + 1)
  in
  find 0

let add_counts w k p =
  f_obj w k @@ fun () ->
  f_int w "visits" p.c.(i_visits);
  f_obj w "cell_pairs" (fun () ->
      for i = i_pair 0 0 to i_pair (n_cells - 1) (n_cells - 1) do f_int w count_keys.(i) p.c.(i) done);
  f_obj w "classes" (fun () ->
      Array.iteri (fun c name -> f_int w name p.c.(i_class c)) class_names);
  f_int w "faults" p.c.(i_faults);
  f_bool w "overflow" p.overflow

(* The [preforce] envelope of a line: each scope's counts when it applies to the line, else
   null; all three null while the observer's update is pending. *)
let add_preforce w ~declaration ~conversion ~outside ~index =
  f_obj w "preforce" @@ fun () ->
  let pending = !pf_pending in
  let scope k p applies = if applies && not pending then add_counts w k p else f_null w k in
  scope "declaration" pf_declaration declaration;
  scope "conversion" pf_conversion conversion;
  scope "outside" pf_outside outside;
  if index > 0 then f_int w "conversion_index" index else f_null w "conversion_index";
  f_bool w "pending" pending

(* ---------------------------------------------------------------- the gc line *)

let gc_line now =
  line ~t:now "gc" @@ fun w ->
  (match !phases with p :: _ -> f_str w "phase" p | [] -> f_null w "phase");
  add_decl_ref w;
  (match !cur_decl with
   | Some d ->
     f_secs w "decl_s" (now -. d.t0);
     add_conv w "decl_conv" decl_acc;
     (* Once [cbn_run] has answered ([m_ran]), its steps are in [steps_sum]. *)
     f_int w "decl_steps"
       (decl_acc.steps_sum + (if !conv_stage = 1 && not !m_ran then !machine_ticks else 0));
     add_stuck w "decl_stuck" decl_acc
   | None ->
     f_null w "decl_s"; f_null w "decl_conv"; f_null w "decl_steps"; f_null w "decl_stuck");
  let st = !conv_stage in
  if st >= 0 then begin
    f_str w "conv_stage" stage_names.(st);
    f_secs w "conv_s" (now -. conv_times.(0));
    f_secs w "conv_stage_s" (now -. conv_times.(1));
    if st >= 1 then f_int w "conv_steps" !machine_ticks else f_null w "conv_steps";
    head_obj w "conv_lhs_head" !conv_lhs;
    head_obj w "conv_rhs_head" !conv_rhs
  end else begin
    f_null w "conv_stage"; f_null w "conv_s"; f_null w "conv_stage_s"; f_null w "conv_steps";
    f_null w "conv_lhs_head"; f_null w "conv_rhs_head"
  end;
  let g = Gc.quick_stat () in
  f_words w "minor_words" g.Gc.minor_words;
  f_words w "major_words" g.Gc.major_words;
  f_int w "minor_collections" g.Gc.minor_collections;
  f_int w "major_collections" g.Gc.major_collections;
  f_int w "heap_words" g.Gc.heap_words;
  f_int w "top_heap_words" g.Gc.top_heap_words;
  add_proc w;
  add_preforce w ~declaration:(in_decl ()) ~conversion:(st >= 0) ~outside:(not (in_decl ()))
    ~index:(if st >= 0 then !conv_index else 0)

(* Called at the end of each major cycle.  It writes nothing while a hook or a line runs
   ([observing]).  Probe errors stay here; a critical exception comes out at this allocation as
   it would without the probe. *)
let on_alarm () =
  if not !observing then
    observe (fun () ->
      let now = wall () in
      if now -. last_gc.(0) >= 30.0 then begin last_gc.(0) <- now; gc_line now end)

let start_alarm t0 =
  last_gc.(0) <- t0;
  alarm := Some (Gc.create_alarm on_alarm)

let stop_alarm () =
  match !alarm with
  | Some a -> Gc.delete_alarm a; alarm := None
  | None -> ()

let phase name f =
  if not on then f ()
  else begin
    let t0 = wall () and c0 = cpu () in
    observe (fun () ->
      if !phases = [] then start_alarm t0;
      phases := name :: !phases;
      if String.equal name "checking" then begin
        reset_counts pf_outside; outside_conversions := 0
      end;
      line ~t:t0 "phase" (fun w -> f_str w "phase" name; f_str w "edge" "start"; f_secs w "cpu" c0));
    let finish exn = observe (fun () ->
      let t1 = wall () and c1 = cpu () in
      (match !phases with _ :: rest -> phases := rest | [] -> ());
      line ~t:t1 "phase" (fun w ->
          f_str w "phase" name; f_str w "edge" "end"; f_secs w "cpu" c1;
          f_secs w "wall_s" (t1 -. t0); f_secs w "cpu_s" (c1 -. c0);
          (match exn with None -> f_null w "exn" | Some e -> f_str w "exn" (Printexc.to_string e));
          f_obj w "outside" (fun () -> add_stuck w "stuck" outside_acc; add_conv w "conv" outside_acc);
          add_preforce w ~declaration:false ~conversion:false ~outside:true ~index:0);
      reset outside_acc;
      if !phases = [] then stop_alarm ())
    in
    match f () with
    | v -> finish None; v
    | exception e ->
      let bt = Printexc.get_raw_backtrace () in
      finish (Some e);
      Printexc.raise_with_backtrace e bt
  end

(* ---------------------------------------------------------------- declarations *)

let decl_start kn decls =
  if on then observe (fun () ->
    let name = kn_name kn and pos = List.length decls in
    let t0 = wall () and c0 = cpu () in
    reset decl_acc;
    reset_counts pf_declaration; decl_conversions := 0;
    line ~t:t0 "decl-start" (fun w -> f_str w "name" name; f_int w "pos" pos; f_secs w "cpu" c0);
    cur_decl :=
      Some { name; pos; t0; c0; gc0 = Gc.quick_stat (); fresh_t = Float.nan; step = Check_fresh })

let fresh_done r =
  if on then observe (fun () -> match !cur_decl with Some d -> d.fresh_t <- wall () | None -> ());
  r

let decl_step s = if on then match !cur_decl with Some d -> d.step <- s | None -> ()

let decl_end ok =
  if on then observe (fun () ->
    match !cur_decl with
    | None -> ()
    | Some d ->
      let t1 = wall () and c1 = cpu () in
      let g = Gc.quick_stat () in
      cur_decl := None;
      line ~t:t1 "decl-end" (fun w ->
          f_str w "name" d.name; f_int w "pos" d.pos;
          f_str w "result" (if ok then "ok" else "error");
          if ok then f_null w "failed_at" else f_str w "failed_at" (step_name d.step);
          f_secs w "wall_s" (t1 -. d.t0);
          f_secs w "cpu_s" (c1 -. d.c0);
          if Float.is_nan d.fresh_t then f_null w "fresh_s" else f_secs w "fresh_s" (d.fresh_t -. d.t0);
          f_words w "minor_words" (g.Gc.minor_words -. d.gc0.Gc.minor_words);
          f_words w "major_words" (g.Gc.major_words -. d.gc0.Gc.major_words);
          f_int w "minor_collections" (g.Gc.minor_collections - d.gc0.Gc.minor_collections);
          f_int w "major_collections" (g.Gc.major_collections - d.gc0.Gc.major_collections);
          f_int w "heap_words" g.Gc.heap_words;
          f_int w "top_heap_words" g.Gc.top_heap_words;
          add_proc w;
          add_stuck w "stuck" decl_acc;
          add_conv w "conv" decl_acc;
          add_preforce w ~declaration:true ~conversion:false ~outside:false ~index:0);
      reset decl_acc)

(* ---------------------------------------------------------------- conversions and the machine *)

let conv_begin t u =
  if on then observe (fun () ->
    let now = wall () in
    conv_times.(0) <- now; conv_times.(1) <- now;
    Array.fill conv_stage_dur 0 3 0.0;
    conv_stage := 0;
    m_ran := false;
    machine_ticks := 0;
    conv_lhs := t; conv_rhs := u;
    reset_counts pf_conversion;
    match !cur_decl with
    | Some _ -> incr decl_conversions; conv_index := !decl_conversions
    | None -> incr outside_conversions; conv_index := !outside_conversions)

(* The stage before [stage] said no: [stage] starts. *)
let conv_next stage =
  if on then observe (fun () ->
    if !conv_stage = stage - 1 then begin
      let now = wall () in
      conv_stage_dur.(stage - 1) <- now -. conv_times.(1);
      conv_times.(1) <- now;
      conv_stage := stage
    end)

let conv_to_machine () = conv_next 1
let conv_to_oracle () = conv_next 2

let no_heads w =
  f_null w "lhs_head"; f_null w "rhs_head"; f_null w "lhs_whnf_head"; f_null w "rhs_whnf_head"

(* The running conversion ends: [refused] and [fuel] say how, [heads] writes the four head
   fields of its [convert] line. *)
let conv_end ~refused ~fuel heads =
  let stage = !conv_stage in
  if stage >= 0 then begin
    let now = wall () in
    conv_stage_dur.(stage) <- now -. conv_times.(1);
    let s = now -. conv_times.(0) in
    conv_stage := -1;
    conv_lhs := no_term; conv_rhs := no_term;
    let a = cur_acc () in
    a.n <- a.n + 1;
    a.dec_n.(stage) <- a.dec_n.(stage) + 1;
    a.dec_s.(stage) <- a.dec_s.(stage) +. s;
    for i = 0 to stage do a.stage_s.(i) <- a.stage_s.(i) +. conv_stage_dur.(i) done;
    if refused then begin
      a.refused <- a.refused + 1;
      if fuel then a.refused_fuel <- a.refused_fuel + 1
    end;
    if a.longest_stage < 0 || s > a.longest_s.(0) then begin
      a.longest_s.(0) <- s; a.longest_stage <- stage
    end;
    if refused || s >= 1.0 then
      line ~t:now "convert" (fun w ->
          add_decl_ref w;
          f_str w "stage" stage_names.(stage);
          f_str w "result" (if refused then "refused" else "ok");
          f_bool w "fuel" fuel;
          f_secs w "s" s;
          f_secs w "syntactic_s" conv_stage_dur.(0);
          if stage >= 1 then f_secs w "machine_s" conv_stage_dur.(1) else f_null w "machine_s";
          if stage >= 2 then f_secs w "oracle_s" conv_stage_dur.(2) else f_null w "oracle_s";
          if !m_ran then begin
            f_str w "machine_answer" !m_answer;
            if String.equal !m_why "" then f_null w "machine_why" else f_str w "machine_why" !m_why;
            if !m_steps < 0 then f_null w "steps" else f_int w "steps" !m_steps
          end else begin
            f_null w "machine_answer"; f_null w "machine_why"; f_null w "steps"
          end;
          heads w;
          add_preforce w ~declaration:(in_decl ()) ~conversion:true ~outside:(not (in_decl ()))
            ~index:!conv_index)
  end

let conv_ok () = if on then observe (fun () -> conv_end ~refused:false ~fuel:false no_heads)

let conv_refused_fuel t u =
  if on then observe (fun () ->
    conv_end ~refused:true ~fuel:true (fun w ->
        head_obj w "lhs_head" t; head_obj w "rhs_head" u;
        f_null w "lhs_whnf_head"; f_null w "rhs_whnf_head"))

let conv_refused t u t' u' =
  if on then observe (fun () ->
    conv_end ~refused:true ~fuel:false (fun w ->
        head_obj w "lhs_head" t; head_obj w "rhs_head" u;
        head_obj w "lhs_whnf_head" t'; head_obj w "rhs_whnf_head" u'))

let add_steps a s =
  a.steps_sum <- a.steps_sum + s;
  if s > a.steps_max then a.steps_max <- s

let machine_ok yes budget left =
  if on then observe (fun () ->
    let steps = int_of_n budget - int_of_n left in
    let i = if yes then 0 else 1 in
    let a = cur_acc () in
    a.runs <- a.runs + 1;
    a.answers.(i) <- a.answers.(i) + 1;
    add_steps a steps;
    m_ran := true; m_answer := answer_names.(i); m_why := ""; m_steps := steps)

let machine_fail why steps =
  if on then observe (fun () ->
    let a = cur_acc () in
    a.runs <- a.runs + 1;
    a.answers.(2) <- a.answers.(2) + 1;
    (match List.find_opt (fun (name, _) -> String.equal name why) a.why with
     | Some (_, n) -> incr n
     | None -> a.why <- (why, ref 1) :: a.why);
    (match steps with
     | Some budget -> let s = int_of_n budget in add_steps a s; m_steps := s
     | None -> a.steps_unknown <- a.steps_unknown + 1; m_steps := -1);
    m_ran := true; m_answer := answer_names.(2); m_why := why)

let machine_stuck kn = if on then observe (fun () -> stuck_add (cur_acc ()) 0 kn)

type reducer_stop = Axiom | Prim_partial | Prim_no_denotation | Prim_not_literal

let reducer_stuck why kn =
  if on then observe (fun () ->
    stuck_add (cur_acc ())
      (match why with
       | Axiom -> 1 | Prim_partial -> 2 | Prim_no_denotation -> 3 | Prim_not_literal -> 4)
      kn)

(* ---------------------------------------------------------------- the first line *)

let () =
  if on then
    line ~t:(wall ()) "probe" (fun w ->
        f_int w "format" 4; f_int w "pid" (Unix.getpid ()); f_str w "ocaml" Sys.ocaml_version;
        f_int w "preforce_schema" 1;
        f_int w "preforce_env_limit" preforce_env_limit;
        f_int w "preforce_counter_max" preforce_counter_max)
