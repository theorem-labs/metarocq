(* BET-2428's probe: see bet2428_probe.mli, and bench/PROBE.md for the lines it prints.  Each
   field's unit and source is in PROBE.md; this file follows its tables in their order. *)

let on = match Sys.getenv_opt "BET2428_PROBE" with Some "1" -> true | _ -> false
let all = on && Sys.getenv_opt "BET2428_PROBE_ALL" = Some "1"

(* Validate before the first event or checker attempt, including with observation off.
   Only the native harness may opt into capture controls; benchmarks never set them. *)
let capture = Sys.getenv_opt "BET2428_CAPTURE" = Some "1"
let all_digits s = s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s
let bad_control name = invalid_arg (name ^ ": expected a finite nonnegative decimal number")
let number name text =
  if text = "" || text.[0] = '-' ||
     not (String.for_all (function '0'..'9' | '.' | 'e' | 'E' | '+' | '-' -> true | _ -> false) text)
  then bad_control name;
  let n = try float_of_string text with Failure _ -> bad_control name in
  if not (Float.is_finite n) || n < 0.0 then bad_control name;
  n

let capture_control name =
  match Sys.getenv_opt name with
  | Some _ when not capture -> invalid_arg (name ^ ": native capture only; set BET2428_CAPTURE=1 in the harness")
  | value -> value

let oracle_cut =
  let n = match Sys.getenv_opt "BET2428_ORACLE_CUT" with
    | None -> 1800.0 | Some text -> number "BET2428_ORACLE_CUT" text in
  if n = 0.0 && not capture then
    invalid_arg "BET2428_ORACLE_CUT: zero is native capture only";
  n
let shadow_threshold =
  match capture_control "BET2428_CAPTURE_SHADOW_THRESHOLD" with
  | None -> 1.0 | Some text -> number "BET2428_CAPTURE_SHADOW_THRESHOLD" text
let shadow_cut =
  Option.map (number "BET2428_CAPTURE_SHADOW_CUT") (capture_control "BET2428_CAPTURE_SHADOW_CUT")
let short_steps =
  match capture_control "BET2428_CAPTURE_SHORT_STEPS" with
  | None -> None
  | Some text ->
    if not (all_digits text) then
      invalid_arg "BET2428_CAPTURE_SHORT_STEPS: expected a nonnegative machine integer";
    Some (try int_of_string text with Failure _ ->
      invalid_arg "BET2428_CAPTURE_SHORT_STEPS: exceeds the machine integer range")

let observer_fault = ref false

(* Probe errors stay inside the observer. Critical runtime/control exceptions, as defined
   by [CErrors.noncritical], propagate with their backtrace. [observing] is true while a hook
   or a line runs. The GC alarm writes nothing then, so that its line can neither take a
   [seq] out of order nor be written inside another line; it tries again at the end of the
   next major cycle. *)
let observing = ref false
let observe f =
  let previous = !observing in
  observing := true;
  match f () with
  | () -> observing := previous
  | exception e when CErrors.noncritical e -> observer_fault := true; observing := previous
  | exception e ->
    let bt = Printexc.get_raw_backtrace () in
    observing := previous;
    Printexc.raise_with_backtrace e bt


(* Unlike best-effort event output, a measurement failure must not supply a result.
   Block the GC alarm while reusable slots and scope counters are being changed. *)
let measuring f =
  let previous = !observing in
  observing := true;
  match f () with
  | value -> observing := previous; value
  | exception e ->
    let bt = Printexc.get_raw_backtrace () in
    observer_fault := true; observing := previous;
    Printexc.raise_with_backtrace e bt
let elapsed now start = max 0.0 (now -. start)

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
(* Controls must round-trip, including positive sub-microsecond limits. Measured durations
   keep their historical six-decimal representation. *)
let f_limit w k v = key w k; Printf.bprintf w.b "%.17g" v
let f_words w k v = key w k; Printf.bprintf w.b "%.0f" v
let f_bool w k v = key w k; Buffer.add_string w.b (if v then "true" else "false")
let f_null w k = key w k; Buffer.add_string w.b "null"
let f_obj w k f = key w k; obj w f

(* One line: the prefix, then [{"ev", "seq", "t", <fields>}], written in one [output_string] and
   flushed.  Any noncritical exception while the line is made or written, from [fields] or from
   the write, loses the line after it took its [seq], so the reader sees a gap. *)
let line ~t ev fields =
  observe (fun () ->
  let current_seq = !seq in
  incr seq;
  let w = { b = Buffer.create 512; first = true } in
  Buffer.add_string w.b "BET2428-PROBE ";
  obj w (fun () ->
    f_str w "ev" ev; f_int w "seq" current_seq; f_secs w "t" t;
    f_bool w "observer_fault" !observer_fault; fields w);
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

let rec positive_of_int n =
  if n = 1 then BinNums.Coq_xH
  else if n land 1 = 0 then BinNums.Coq_xO (positive_of_int (n lsr 1))
  else BinNums.Coq_xI (positive_of_int (n lsr 1))
let short_override = Option.map (function
  | 0 -> BinNums.N0 | n -> BinNums.Npos (positive_of_int n)) short_steps
let short_budget original = match short_override with None -> original | Some n -> n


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

let stage_names = [| "syntactic"; "short-machine"; "oracle"; "full-machine" |]
let answer_names = [| "CbnYes"; "CbnNoRule"; "CbnFail" |]

(* The counts of one declaration, or of the time no declaration is open. *)
type acc = {
  stuck : int array KnTbl.t;  (* a constant's counts, by place *)
  mutable last : (Kernames.kername * int array) option;  (* the last constant counted *)
  mutable n : int;
  mutable entries : int;  (* every conversion entry, including unprinted and open calls *)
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
  stuck = KnTbl.create 64; last = None; n = 0; entries = 0;
  dec_n = Array.make 4 0; dec_s = Array.make 4 0.0; stage_s = Array.make 4 0.0;
  refused = 0; refused_fuel = 0; runs = 0; answers = Array.make 3 0; why = [];
  steps_sum = 0; steps_max = -1; steps_unknown = 0;
  longest_s = Array.make 1 0.0; longest_stage = -1;
}

let reset a =
  KnTbl.reset a.stuck; a.last <- None; a.n <- 0; a.entries <- 0;
  Array.fill a.dec_n 0 4 0; Array.fill a.dec_s 0 4 0.0; Array.fill a.stage_s 0 4 0.0;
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

(* Slots are reused between conversions, never allocated per machine tick. A shadow has
   its own slot and never contributes to the deciding-stage or machine aggregates. *)
type attempt = {
  mutable budget : int;
  mutable answer : string;
  mutable reason : string;
  mutable seconds : float;
  mutable cpu_s : float;
  mutable minor_words : float;
  mutable major_words : float;
  mutable steps : int;
  mutable closed : bool;
  mutable full : bool;  (* CPU and GC deltas measured; syntactic attempts keep wall only *)
  mutable wall0 : float;
  mutable cpu0 : float;
  mutable minor0 : float;
  mutable major0 : float;
  mutable limit : float;
  mutable conversion_depth : int;
  mutable reduction_depth : int;
  mutable conversion_units : int;
  mutable reduction_units : int;
  mutable timer_checks : int;
  mutable cut : bool;
}

let new_attempt () = {
  budget = -1; answer = ""; reason = ""; seconds = 0.0; cpu_s = 0.0;
  minor_words = 0.0; major_words = 0.0; steps = -1; closed = false; full = false;
  wall0 = 0.0; cpu0 = 0.0; minor0 = 0.0; major0 = 0.0; limit = 0.0;
  conversion_depth = 0; reduction_depth = 0; conversion_units = 0;
  reduction_units = 0; timer_checks = 0; cut = false;
}
let attempts = Array.init 4 (fun _ -> new_attempt ())
let shadow = new_attempt ()
let shadow_ran = ref false
let shadow_active = ref false
let conv_stage = ref (-1)
let conv_idx = ref (-1)
(* The key is computed only for a conversion that reaches a shadow or a verdict oracle,
   after the machine attempt closed and before the oracle attempt opens: never inside a
   timed region and never for the many conversions that need no key. -1: not computed. *)
let conv_key = ref (-1)
let machine_ticks = ref 0

(* One-shot callbacks let the native harness supply a debug-enabled exception origin
   without changing how the benchmark checker is compiled. *)
type sample_site = Conversion_start | Machine_end | Conversion_end
let sample_failure : (sample_site * (unit -> unit)) option ref = ref None
let capture_fail_sample site fail =
  if not capture || not on then invalid_arg "capture_fail_sample: requires native capture and observation";
  if !sample_failure <> None then invalid_arg "capture_fail_sample: another failure is armed";
  sample_failure := Some (site, fail)
let check_sample_failure site =
  if capture then match !sample_failure with
  | Some (expected, fail) when site = expected ->
    sample_failure := None;
    fail ();
    invalid_arg "capture_fail_sample: failure callback returned"
  | _ -> ()
let m_ran = ref false

let is_machine stage = stage = 1 || stage = 3
let live_ticks stage = if is_machine stage && not !m_ran then !machine_ticks else -1

(* Machine and oracle attempts sample CPU and GC counters; the syntactic attempt, which
   every conversion makes, keeps the format-3 cost of one wall-clock read at each edge. *)
let start_attempt ?(full = true) a = measuring (fun () ->
  a.full <- full;
  if not full then check_sample_failure Conversion_start;
  if full then begin
    let g = Gc.quick_stat () in
    a.cpu0 <- cpu (); a.minor0 <- g.Gc.minor_words; a.major0 <- g.Gc.major_words
  end;
  a.wall0 <- wall ();
  a.closed <- false)

let finish_attempt a =
  if not a.closed then measuring (fun () ->
    check_sample_failure (if a.full then Machine_end else Conversion_end);
    let t = wall () in
    a.seconds <- elapsed t a.wall0;
    if a.full then begin
      let c = cpu () in
      let g = Gc.quick_stat () in
      a.cpu_s <- elapsed c a.cpu0;
      a.minor_words <- g.Gc.minor_words -. a.minor0;
      a.major_words <- g.Gc.major_words -. a.major0
    end;
    a.closed <- true)

let f_key w k = if k < 0 then f_null w "key" else f_int w "key" k

let oracle_key le gamma t u =
  measuring (fun () -> Hashtbl.hash_param 1000 100000 (le, gamma, t, u))

(* The extracted modules own the typed FuelS/FuelO construction. These int refs and
   the callback need no dependency on PCUICFuelEta (which is later in the mlpack).
   A unit is a request, including a request that trips the timer. Depth counts only
   supplied FuelS constructors; the root is one. Siblings do not decrement depth. *)
let oracle_active = ref false
let counting_fuel_active () = on && !oracle_active
let oracle_cut_flag = ref false
let conversion_depth = ref 0
let reduction_depth = ref 0
let conversion_units = ref 0
let reduction_units = ref 0
let fuel_units = ref 0
let timer_checks = ref 0
let oracle_cpu0 = Array.make 1 0.0
let oracle_limit = Array.make 1 0.0

let timer_check () =
  (* Set the alarm guard before any allocation at the boundary. A GC snapshot must
     not see unit 4096 with its timer check still pending. *)
  measuring (fun () ->
    if !timer_checks = max_int then failwith "probe timer counter overflow";
    incr timer_checks;
    if elapsed (cpu ()) oracle_cpu0.(0) >= oracle_limit.(0) then oracle_cut_flag := true)

let fuel_request conversion depth =
  if not !oracle_active then true
  else if !oracle_cut_flag then false
  else begin
    let units = if conversion then conversion_units else reduction_units in
    let maximum = if conversion then conversion_depth else reduction_depth in
    if depth <= 0 || !fuel_units = max_int || !units = max_int then begin
      observer_fault := true; failwith "probe fuel counter overflow"
    end;
    incr units; incr fuel_units;
    if !fuel_units land 4095 = 0 then timer_check ();
    if !oracle_cut_flag then false
    else begin if depth > !maximum then maximum := depth; true end
  end

let save_fuel a =
  a.conversion_depth <- !conversion_depth; a.reduction_depth <- !reduction_depth;
  a.conversion_units <- !conversion_units; a.reduction_units <- !reduction_units;
  a.timer_checks <- !timer_checks; a.cut <- !oracle_cut_flag

let oracle_fields w a ~active =
  f_limit w "limit_s" a.limit;
  f_int w "conversion_depth" (if active then !conversion_depth else a.conversion_depth);
  f_int w "reduction_depth" (if active then !reduction_depth else a.reduction_depth);
  f_int w "conversion_units" (if active then !conversion_units else a.conversion_units);
  f_int w "reduction_units" (if active then !reduction_units else a.reduction_units);
  f_int w "timer_checks" (if active then !timer_checks else a.timer_checks);
  f_bool w "cut" (if active then !oracle_cut_flag else a.cut)

let measured_obj w name a ~active ~steps ~oracle =
  obj w (fun () ->
    f_str w "stage" name;
    if a.budget < 0 then f_null w "budget" else f_int w "budget" a.budget;
    if active then begin f_null w "answer"; f_null w "why" end
    else begin
      f_str w "answer" a.answer;
      if a.reason = "" then f_null w "why" else f_str w "why" a.reason
    end;
    if not a.full then begin
      f_secs w "seconds" (if active then elapsed (wall ()) a.wall0 else a.seconds);
      f_null w "cpu_s"; f_null w "minor_words"; f_null w "major_words"
    end else if active then begin
      let c = cpu () and t = wall () in
      let g = Gc.quick_stat () in
      f_secs w "seconds" (elapsed t a.wall0); f_secs w "cpu_s" (elapsed c a.cpu0);
      f_words w "minor_words" (g.Gc.minor_words -. a.minor0);
      f_words w "major_words" (g.Gc.major_words -. a.major0)
    end else begin
      f_secs w "seconds" a.seconds; f_secs w "cpu_s" a.cpu_s;
      f_words w "minor_words" a.minor_words; f_words w "major_words" a.major_words
    end;
    if steps < 0 then f_null w "steps" else f_int w "steps" steps;
    if oracle then oracle_fields w a ~active
    else begin
      List.iter (f_null w) ["limit_s"; "conversion_depth"; "reduction_depth";
                           "conversion_units"; "reduction_units"; "timer_checks"];
      f_bool w "cut" false
    end)

let attempt_obj w stage ~active ~steps =
  measured_obj w stage_names.(stage) attempts.(stage) ~active ~steps ~oracle:(stage = 2)

let add_shadow w =
  if not !shadow_ran then f_null w "shadow"
  else begin
    key w "shadow";
    measured_obj w "shadow-oracle" shadow ~active:!shadow_active ~steps:(-1) ~oracle:true
  end

(* The first [count] attempts, all completed. *)
let add_attempts w count =
  key w "attempts";
  Buffer.add_char w.b '['; w.first <- true;
  for stage = 0 to count - 1 do
    let a = attempts.(stage) in
    sep w; attempt_obj w stage ~active:false ~steps:a.steps
  done;
  Buffer.add_char w.b ']'; w.first <- false

let conversion_seconds completed =
  let seconds = ref 0.0 in
  for stage = 0 to completed - 1 do seconds := !seconds +. attempts.(stage).seconds done;
  !seconds

let conversion_steps completed =
  let steps = ref 0 in
  for stage = 0 to completed - 1 do
    if is_machine stage && attempts.(stage).steps >= 0 then
      steps := !steps + attempts.(stage).steps
  done;
  !steps

(* The two terms of the running conversion, for the heads of the [gc] line; [no_term] when none
   runs, so that the probe keeps no term alive after its conversion. *)
let no_term = PCUICAst.Coq_tRel Datatypes.O
let conv_lhs = ref no_term
let conv_rhs = ref no_term

let gc_line now =
  line ~t:now "gc" @@ fun w ->
  let st = !conv_stage in
  let live = live_ticks st in
  (match !phases with p :: _ -> f_str w "phase" p | [] -> f_null w "phase");
  add_decl_ref w;
  (match !cur_decl with
   | Some d ->
     f_secs w "decl_s" (now -. d.t0);
     add_conv w "decl_conv" decl_acc;
     (* Answered machine steps are already in the declaration accumulator. *)
     f_int w "decl_steps" (decl_acc.steps_sum + max 0 live);
     add_stuck w "decl_stuck" decl_acc
   | None ->
     f_null w "decl_s"; f_null w "decl_conv"; f_null w "decl_steps"; f_null w "decl_stuck");
  if st >= 0 then begin
    let a = attempts.(st) in
    let seconds = if a.closed then 0.0 else elapsed now a.wall0
    and steps = if live >= 0 then live else a.steps in
    let completed = if a.closed then st + 1 else st in
    f_int w "idx" !conv_idx; f_key w !conv_key;
    f_str w "conv_stage" stage_names.(st);
    f_secs w "conv_s" (conversion_seconds completed +. seconds);
    f_secs w "conv_stage_s" seconds;
    f_int w "conv_steps" (conversion_steps completed + (if a.closed then 0 else max 0 steps));
    add_attempts w completed;
    key w "active_attempt";
    if a.closed then Buffer.add_string w.b "null" else attempt_obj w st ~active:true ~steps;
    add_shadow w;
    head_obj w "conv_lhs_head" !conv_lhs;
    head_obj w "conv_rhs_head" !conv_rhs
  end else begin
    f_null w "idx"; f_null w "key";
    f_null w "conv_stage"; f_null w "conv_s"; f_null w "conv_stage_s"; f_null w "conv_steps";
    add_attempts w 0; f_null w "active_attempt"; f_null w "shadow";
    f_null w "conv_lhs_head"; f_null w "conv_rhs_head"
  end;
  let g = Gc.quick_stat () in
  f_words w "minor_words" g.Gc.minor_words;
  f_words w "major_words" g.Gc.major_words;
  f_int w "minor_collections" g.Gc.minor_collections;
  f_int w "major_collections" g.Gc.major_collections;
  f_int w "heap_words" g.Gc.heap_words;
  f_int w "top_heap_words" g.Gc.top_heap_words;
  add_proc w

(* Called at the end of each major cycle. It writes nothing while a hook or a line runs
   ([observing]). Probe errors stay here; a critical exception comes out at this allocation as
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
      line ~t:t0 "phase" (fun w -> f_str w "phase" name; f_str w "edge" "start"; f_secs w "cpu" c0));
    let finish exn = observe (fun () ->
      let t1 = wall () and c1 = cpu () in
      (match !phases with _ :: rest -> phases := rest | [] -> ());
      line ~t:t1 "phase" (fun w ->
          f_str w "phase" name; f_str w "edge" "end"; f_secs w "cpu" c1;
          f_secs w "wall_s" (t1 -. t0); f_secs w "cpu_s" (c1 -. c0);
          (match exn with None -> f_null w "exn" | Some e -> f_str w "exn" (Printexc.to_string e));
          f_obj w "outside" (fun () -> add_stuck w "stuck" outside_acc; add_conv w "conv" outside_acc));
      reset outside_acc;
      if !phases = [] then stop_alarm ())
    in
    match f () with
    | v -> finish None; v
    | exception e ->
      let bt = Printexc.get_raw_backtrace () in
      (try finish (Some e) with _ -> observer_fault := true);
      Printexc.raise_with_backtrace e bt
  end

(* ---------------------------------------------------------------- declarations *)

let decl_start kn decls =
  if on then observe (fun () ->
    let name = kn_name kn and pos = List.length decls in
    let t0 = wall () and c0 = cpu () in
    reset decl_acc;
    line ~t:t0 "decl-start" (fun w -> f_str w "name" name; f_int w "pos" pos; f_secs w "cpu" c0);
    cur_decl :=
      Some { name; pos; t0; c0; gc0 = Gc.quick_stat (); fresh_t = Float.nan; step = Check_fresh }
  )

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
          add_conv w "conv" decl_acc);
      reset decl_acc)

(* ---------------------------------------------------------------- conversions and the machine *)

let conv_begin t u =
  if on then measuring (fun () ->
    if !conv_stage >= 0 || !oracle_active then begin
      observer_fault := true; failwith "probe: reentrant conversion"
    end;
    conv_key := -1;
    let a = cur_acc () in
    if a.entries = max_int then begin observer_fault := true; failwith "probe conversion index overflow" end;
    conv_idx := a.entries; a.entries <- a.entries + 1;
    Array.iter (fun a ->
      a.budget <- -1; a.answer <- ""; a.reason <- ""; a.seconds <- 0.0;
      a.cpu_s <- 0.0; a.minor_words <- 0.0; a.major_words <- 0.0;
      a.steps <- -1; a.closed <- false; a.full <- false) attempts;
    shadow_ran := false; shadow_active := false;
    conv_lhs := t; conv_rhs := u;
    conv_stage := 0; m_ran := false; machine_ticks := 0;
    start_attempt ~full:false attempts.(0)
  )

let conv_abort () =
  if on then begin
    oracle_active := false; shadow_active := false;
    conv_stage := -1; conv_lhs := no_term; conv_rhs := no_term
  end

let conv_next stage =
  let previous = !conv_stage in
  if previous >= 0 then finish_attempt attempts.(previous);
  conv_stage := stage; m_ran := false; machine_ticks := 0

let conv_to_machine budget =
  if on then measuring (fun () ->
    attempts.(0).answer <- "different"; attempts.(1).budget <- int_of_n budget;
    conv_next 1; start_attempt attempts.(1))

let conv_to_full_machine budget =
  if on then measuring (fun () ->
    attempts.(3).budget <- int_of_n budget; conv_next 3; start_attempt attempts.(3))

(* All timer/counter failures here escape: an observer fault cannot supply acceptance.
   The checker exception arm clears the scope without measuring or writing (and hence
   without replacing the original exception or backtrace with a cleanup failure). *)
let with_oracle ?(is_shadow=false) ?(verdict=false) a limit f fuel cut_error =
  try
    measuring (fun () ->
      if !oracle_active then failwith "probe: nested oracle scope";
      if verdict then conv_next 2;
      a.limit <- limit; a.answer <- ""; a.reason <- "";
      conversion_depth := 0; reduction_depth := 0; conversion_units := 0; reduction_units := 0;
      fuel_units := 0; timer_checks := 0; oracle_cut_flag := false;
      start_attempt a;
      oracle_cpu0.(0) <- a.cpu0; oracle_limit.(0) <- limit;
      oracle_active := true;
      if is_shadow then begin shadow_ran := true; shadow_active := true end;
      timer_check ());
    let result = if !oracle_cut_flag then Some cut_error else f () in
    measuring (fun () ->
      finish_attempt a; save_fuel a;
      let result =
        if a.cut then begin a.answer <- "cut"; a.reason <- "cpu-limit"; Some cut_error end
        else begin
          (match result with
           | None -> a.answer <- "accepted"
           | Some e -> match fuel e with
             | None -> a.answer <- "error"
             | Some site -> a.answer <- "fuel"; a.reason <- Caml_bytestring.caml_string_of_bytestring site);
          result
        end
      in
      oracle_active := false; if is_shadow then shadow_active := false;
      result)
  with e ->
    let bt = Printexc.get_raw_backtrace () in
    oracle_active := false; shadow_active := false;
    Printexc.raise_with_backtrace e bt

let run_oracle ~key ~shadow:is_shadow f fuel cut_error =
  if not on then f ()
  else begin
    (* Outside every attempt: the machine attempt has closed, the oracle has not opened. *)
    conv_key := key;
    if is_shadow then begin
      let limit = match shadow_cut with Some n -> n | None -> attempts.(1).cpu_s in
      with_oracle ~is_shadow:true shadow limit f fuel cut_error
    end else
      with_oracle ~verdict:true attempts.(2) oracle_cut f fuel cut_error
  end

let shadow_due () =
  on && !conv_stage = 1 && attempts.(1).answer = "CbnYes" &&
  attempts.(1).cpu_s >= shadow_threshold

let capture_fuel ?limit name f fuel cut_error =
  if not capture || not on then invalid_arg "capture_fuel: requires BET2428_CAPTURE=1 and BET2428_PROBE=1";
  let a = new_attempt () in
  let limit = match limit with None -> oracle_cut | Some n ->
    if not (Float.is_finite n) || n < 0.0 then invalid_arg "capture_fuel: invalid limit"; n in
  ignore (with_oracle a limit f fuel cut_error);
  line ~t:(wall ()) "fuel" (fun w ->
    f_str w "sample" name; key w "oracle";
    measured_obj w "capture-oracle" a ~active:false ~steps:(-1) ~oracle:true)

let machine_begin budget =
  if on then begin
    machine_ticks := 0; m_ran := false;
    if is_machine !conv_stage then attempts.(!conv_stage).budget <- int_of_n budget
  end

let no_heads w =
  f_null w "lhs_head"; f_null w "rhs_head"; f_null w "lhs_whnf_head"; f_null w "rhs_whnf_head"

let conv_end ~refused ~fuel heads =
  let stage = !conv_stage in
  if stage >= 0 then begin
    let now = wall () in
    if stage = 0 then attempts.(0).answer <- "equal";
    finish_attempt attempts.(stage);
    let s = conversion_seconds (stage + 1) in
    conv_abort ();
    let a = cur_acc () in
    a.n <- a.n + 1;
    a.dec_n.(stage) <- a.dec_n.(stage) + 1;
    a.dec_s.(stage) <- a.dec_s.(stage) +. s;
    for i = 0 to stage do a.stage_s.(i) <- a.stage_s.(i) +. attempts.(i).seconds done;
    if refused then begin
      a.refused <- a.refused + 1;
      if fuel then a.refused_fuel <- a.refused_fuel + 1
    end;
    if a.longest_stage < 0 || s > a.longest_s.(0) then begin
      a.longest_s.(0) <- s; a.longest_stage <- stage
    end;
    if all || refused || s >= 1.0 || !shadow_ran || stage >= 2 then
      line ~t:now "convert" (fun w ->
          add_decl_ref w;
          f_int w "idx" !conv_idx; f_key w !conv_key;
          f_str w "stage" stage_names.(stage);
          f_str w "result" (if refused then "refused" else "ok");
          f_bool w "fuel" fuel; f_secs w "s" s;
          add_attempts w (stage + 1);
          add_shadow w;
          f_secs w "syntactic_s" attempts.(0).seconds;
          if stage >= 1 then
            f_secs w "machine_s" (attempts.(1).seconds +. attempts.(3).seconds)
          else f_null w "machine_s";
          if stage >= 2 then f_secs w "oracle_s" attempts.(2).seconds else f_null w "oracle_s";
          heads w)
  end

let finish_conversion f =
  match measuring f with
  | () -> ()
  | exception e ->
    let bt = Printexc.get_raw_backtrace () in
    conv_abort ();
    Printexc.raise_with_backtrace e bt

let conv_ok () = if on then finish_conversion (fun () -> conv_end ~refused:false ~fuel:false no_heads)

let conv_refused_fuel t u =
  if on then finish_conversion (fun () ->
    conv_end ~refused:true ~fuel:true (fun w ->
        head_obj w "lhs_head" t; head_obj w "rhs_head" u;
        f_null w "lhs_whnf_head"; f_null w "rhs_whnf_head"))

let conv_refused t u t' u' =
  if on then finish_conversion (fun () ->
    conv_end ~refused:true ~fuel:false (fun w ->
        head_obj w "lhs_head" t; head_obj w "rhs_head" u;
        head_obj w "lhs_whnf_head" t'; head_obj w "rhs_whnf_head" u'))

let add_steps a s =
  a.steps_sum <- a.steps_sum + s;
  if s > a.steps_max then a.steps_max <- s

let machine_answer answer why steps =
  if is_machine !conv_stage then finish_attempt attempts.(!conv_stage);
  let a = cur_acc () in
  a.runs <- a.runs + 1;
  a.answers.(answer) <- a.answers.(answer) + 1;
  if why <> "" then
    (match List.find_opt (fun (name, _) -> String.equal name why) a.why with
     | Some (_, n) -> incr n
     | None -> a.why <- (why, ref 1) :: a.why);
  if steps < 0 then a.steps_unknown <- a.steps_unknown + 1 else add_steps a steps;
  m_ran := true;
  if is_machine !conv_stage then begin
    let current = attempts.(!conv_stage) in
    current.answer <- answer_names.(answer); current.reason <- why; current.steps <- steps
  end

let machine_ok yes budget left =
  if on then measuring (fun () ->
    machine_answer (if yes then 0 else 1) "" (int_of_n budget - int_of_n left))

let machine_fail why steps =
  if on then measuring (fun () ->
    machine_answer 2 why (match steps with Some n -> int_of_n n | None -> -1))

let machine_stuck kn = if on then observe (fun () -> stuck_add (cur_acc ()) 0 kn)

type reducer_stop = Axiom | Prim_partial | Prim_no_denotation | Prim_not_literal

let reducer_stuck why kn =
  if on then observe (fun () ->
    if not !shadow_active then
      stuck_add (cur_acc ())
        (match why with
         | Axiom -> 1 | Prim_partial -> 2 | Prim_no_denotation -> 3 | Prim_not_literal -> 4)
        kn)

(* ---------------------------------------------------------------- the first line *)

let () =
  if on then observe (fun () ->
    line ~t:(wall ()) "probe" (fun w ->
        f_int w "format" 5; f_int w "pid" (Unix.getpid ()); f_str w "ocaml" Sys.ocaml_version;
        f_bool w "capture" capture;
        f_bool w "all" all;
        (match short_steps with
         | None -> f_null w "short_steps"
         | Some n -> f_int w "short_steps" n);
        f_limit w "oracle_cut_s" oracle_cut;
        f_limit w "shadow_threshold_s" shadow_threshold;
        (match shadow_cut with None -> f_null w "shadow_cut_s" | Some n -> f_limit w "shadow_cut_s" n);
        f_int w "timer_interval" 4096; f_int w "idx_base" 0;
        f_int w "key_meaningful" 1000; f_int w "key_total" 100000))
