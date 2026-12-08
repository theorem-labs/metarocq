(* BET-2428's guard profile: see guard_profile.mli, and bench/PROBE.md, "BET2428-GUARD", for the lines it
   prints.  This file follows PROBE.md's tables in their order. *)

let stages = [| "H1"; "H2"; "N"; "O"; "ID"; "E" |]
let n_stages = 6
let cell_names = [| "susp"; "done"; "busy"; "fwd"; "missing" |]
let n_counts = 24
let batch_visits = 1 lsl 20
let counter_max = (1 lsl 53) - 1
let protocol_format = 1
let seed_max = (1 lsl 30) - 1
let q_max = 1 lsl 30

(* The header's clock calibration: the smallest positive step of the CPU clock over its first
   [resolution_changes] steps (at most [resolution_reads] reads), then [bracket_n] empty brackets. *)
let resolution_changes = 16
let resolution_reads = 4_000_000
let bracket_n = 100_000

let mode_env = "BET2428_GUARD_MODE"
let seed_env = "BET2428_GUARD_SEED"
let q_env = "BET2428_GUARD_DENOMINATOR"
let decl_env = "BET2428_GUARD_DECL"
let probe_env = "BET2428_PROBE"

type mode = Off | Timed | Empty

let mode_name = function Off -> "off" | Timed -> "timed" | Empty -> "empty"

(* ---------------------------------------------------------------- the noncritical observer boundary *)

(* The boundary of bet2428_probe.ml's census branch (READER 94f1c7dd, [observe]), under its own name.
   Observer errors stay inside the observer: a noncritical exception of the observer's bookkeeping is
   counted as a fault, which makes the profile's data invalid (PROBE.md, [decl-end]'s [faults]), and the
   checker goes on.  Critical runtime and control exceptions, those that [CErrors.noncritical] rejects,
   are counted too and propagate with their backtrace.  [observing] is true while the observer writes a
   line: the serialization guard, which [visit] reads. *)
let observing = ref false
let faults = ref 0
let first_fault : string option ref = ref None
let critical_fault = Some "a critical exception in the observer"

let count_fault () = if !faults < counter_max then incr faults

let note_fault text =
  count_fault ();
  match !first_fault with None -> first_fault := Some text | Some _ -> ()

let shielded f =
  let previous = !observing in
  observing := true;
  match f () with
  | () -> observing := previous
  | exception e when CErrors.noncritical e ->
    observing := previous;
    note_fault (try Printexc.to_string e with e' when CErrors.noncritical e' -> "an unprintable exception")
  | exception e ->
    let bt = Printexc.get_raw_backtrace () in
    observing := previous;
    count_fault ();
    (match !first_fault with None -> first_fault := critical_fault | Some _ -> ());
    Printexc.raise_with_backtrace e bt

(* ---------------------------------------------------------------- the line writer *)

let prefix = "BET2428-GUARD "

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

(* A JSON value being made: [first] is true until the innermost open object or list has a member. *)
type w = { b : Buffer.t; mutable first : bool }

let sep w = if w.first then w.first <- false else Buffer.add_char w.b ','
let key w k = sep w; add_json_string w.b k; Buffer.add_char w.b ':'

let obj w f =
  Buffer.add_char w.b '{'; w.first <- true; f (); Buffer.add_char w.b '}'; w.first <- false

let f_str w k v = key w k; add_json_string w.b v
let f_int w k v = key w k; Buffer.add_string w.b (string_of_int v)

(* Round-trip precision (17 significant digits), never the probe's six decimals; a value that is not
   finite is written [null], which the reader refuses. *)
let f_num w k v =
  key w k;
  if Float.is_finite v then Printf.bprintf w.b "%.17g" v else Buffer.add_string w.b "null"

let f_bool w k v = key w k; Buffer.add_string w.b (if v then "true" else "false")
let f_null w k = key w k; Buffer.add_string w.b "null"
let f_obj w k f = key w k; obj w f
let f_opt_str w k = function Some v -> f_str w k v | None -> f_null w k

let f_strs w k items =
  key w k;
  Buffer.add_char w.b '[';
  Array.iteri (fun i s -> if i > 0 then Buffer.add_char w.b ','; add_json_string w.b s) items;
  Buffer.add_char w.b ']'

(* One line: the prefix, then [{"ev", "format", "seq", "t", "cpu", <fields>}], written in one
   [output_string] and flushed, inside the boundary.  The line takes its [seq] first: a fault while it is
   made or written loses the line and keeps its [seq], so the reader sees a gap. *)
let line ev fields =
  shielded (fun () ->
      let n = !seq in
      incr seq;
      let w = { b = Buffer.create 2048; first = true } in
      Buffer.add_string w.b prefix;
      obj w (fun () ->
          f_str w "ev" ev;
          f_int w "format" protocol_format;
          f_int w "seq" n;
          f_num w "t" (Unix.gettimeofday ());
          f_num w "cpu" (Sys.time ());
          fields w);
      Buffer.add_char w.b '\n';
      output_string stderr (Buffer.contents w.b);
      flush stderr)

(* ---------------------------------------------------------------- the configuration *)

type config = { mode : mode; seed : int; q : int; target : string option }

(* A decimal whole number of [lo] to [hi]: digits only, no sign, space or leading zero. *)
let whole text lo hi =
  let n = String.length text in
  if n = 0 || n > 10 || (n > 1 && text.[0] = '0')
     || not (String.for_all (fun c -> c >= '0' && c <= '9') text)
  then None
  else
    let v = int_of_string text in
    if v < lo || v > hi then None else Some v

let requested_vars = [ mode_env; seed_env; q_env; decl_env ]

(* None: nothing is requested.  [Some (Ok c)]: a valid request.  [Some (Error reason)]: refused. *)
let read_config () =
  let get = Sys.getenv_opt in
  if List.for_all (fun v -> get v = None) requested_vars then None
  else
    Some
      (match get mode_env, get seed_env, get q_env with
       | Some m, Some s, Some q ->
         let mode =
           match m with "off" -> Some Off | "timed" -> Some Timed | "empty" -> Some Empty | _ -> None
         in
         (match mode, whole s 0 seed_max, whole q 1 q_max with
          | None, _, _ -> Error (Printf.sprintf "%s is %S: not off, timed or empty" mode_env m)
          | _, None, _ ->
            Error (Printf.sprintf "%s is %S: not a whole number of 0 to %d" seed_env s seed_max)
          | _, _, None -> Error (Printf.sprintf "%s is %S: not a whole number of 1 to %d" q_env q q_max)
          | Some mode, Some seed, Some q ->
            let target = get decl_env in
            if target = Some "" then Error (Printf.sprintf "%s is empty" decl_env)
            else if mode <> Off && target = None then
              Error (Printf.sprintf "%s is not set: mode %s needs the target declaration" decl_env
                       (mode_name mode))
            else if get probe_env <> Some "1" then
              Error (Printf.sprintf "%s is not 1: the declaration hooks of Bet2428_probe open the target"
                       probe_env)
            else Ok { mode; seed; q; target })
       | _ ->
         let missing = List.filter (fun v -> get v = None) [ mode_env; seed_env; q_env ] in
         Error ("an incomplete request: " ^ String.concat ", " missing
                ^ " not set; all three are required when any is"))

let config =
  match read_config () with
  | None -> None
  | Some (Ok c) -> Some c
  | Some (Error reason) ->
    line "refused" (fun w ->
        f_str w "reason" reason;
        f_obj w "env" (fun () ->
            List.iter (fun v -> f_opt_str w v (Sys.getenv_opt v)) (requested_vars @ [ probe_env ])));
    failwith ("BET2428-GUARD: refused: " ^ reason)

let mode = match config with Some c -> c.mode | None -> Off
let empty_mode = mode = Empty
let seed = match config with Some c -> c.seed | None -> 0
let q = match config with Some c -> c.q | None -> 1
let target = match config with Some c -> c.target | None -> None

(* log (1 - 1/q), for the sampler's geometric gaps; unused when q = 1. *)
let log_keep = if q > 1 then Float.log1p (-. (1.0 /. float_of_int q)) else 0.0

(* ---------------------------------------------------------------- the counts *)

(* The counts of one batch, its copy while its line is written, or an activation's totals. *)
type acc = {
  counts : int array;  (* [n_counts]: guard_profile.mli's layout *)
  visits : int array;  (* one cell *)
  selected : int array;  (* by stage *)
  reached : int array;
  aborted : int array;
  zeros : int array;
  negatives : int array;
  sums : float array;
  sumsqs : float array;
  mins : float array;
  maxs : float array;
}

let new_acc () = {
  counts = Array.make n_counts 0; visits = Array.make 1 0;
  selected = Array.make n_stages 0; reached = Array.make n_stages 0; aborted = Array.make n_stages 0;
  zeros = Array.make n_stages 0; negatives = Array.make n_stages 0;
  sums = Array.make n_stages 0.0; sumsqs = Array.make n_stages 0.0;
  mins = Array.make n_stages infinity; maxs = Array.make n_stages neg_infinity;
}

(* [reset_acc], [copy_acc] and [accumulate] allocate nothing, so a batch's close allocates first in its
   line, inside the boundary ([close_batch]). *)
let reset_acc a =
  Array.fill a.counts 0 n_counts 0; a.visits.(0) <- 0;
  Array.fill a.selected 0 n_stages 0; Array.fill a.reached 0 n_stages 0;
  Array.fill a.aborted 0 n_stages 0; Array.fill a.zeros 0 n_stages 0;
  Array.fill a.negatives 0 n_stages 0;
  Array.fill a.sums 0 n_stages 0.0; Array.fill a.sumsqs 0 n_stages 0.0;
  Array.fill a.mins 0 n_stages infinity; Array.fill a.maxs 0 n_stages neg_infinity

let copy_acc src dst =
  Array.blit src.counts 0 dst.counts 0 n_counts; dst.visits.(0) <- src.visits.(0);
  Array.blit src.selected 0 dst.selected 0 n_stages; Array.blit src.reached 0 dst.reached 0 n_stages;
  Array.blit src.aborted 0 dst.aborted 0 n_stages; Array.blit src.zeros 0 dst.zeros 0 n_stages;
  Array.blit src.negatives 0 dst.negatives 0 n_stages;
  Array.blit src.sums 0 dst.sums 0 n_stages; Array.blit src.sumsqs 0 dst.sumsqs 0 n_stages;
  Array.blit src.mins 0 dst.mins 0 n_stages; Array.blit src.maxs 0 dst.maxs 0 n_stages

let batch = new_acc ()
let snapshot = new_acc ()
let totals = new_acc ()
let counts = batch.counts

(* An activation's totals passed [counter_max]: a count of its totals is then [counter_max]. *)
let overflow = ref false

(* The checked counters: [dst.(i) + src.(i)], or [counter_max] and [overflow]. *)
let add_checked dst src =
  for i = 0 to Array.length dst - 1 do
    let a = dst.(i) and b = src.(i) in
    if a > counter_max - b then begin overflow := true; dst.(i) <- counter_max end
    else dst.(i) <- a + b
  done

(* The totals take the closed batch: the counts checked, the seconds summed in batch order, the
   extremes kept. *)
let accumulate () =
  add_checked totals.counts snapshot.counts;
  add_checked totals.visits snapshot.visits;
  add_checked totals.selected snapshot.selected;
  add_checked totals.reached snapshot.reached;
  add_checked totals.aborted snapshot.aborted;
  add_checked totals.zeros snapshot.zeros;
  add_checked totals.negatives snapshot.negatives;
  for i = 0 to n_stages - 1 do
    totals.sums.(i) <- totals.sums.(i) +. snapshot.sums.(i);
    totals.sumsqs.(i) <- totals.sumsqs.(i) +. snapshot.sumsqs.(i);
    if snapshot.mins.(i) < totals.mins.(i) then totals.mins.(i) <- snapshot.mins.(i);
    if snapshot.maxs.(i) > totals.maxs.(i) then totals.maxs.(i) <- snapshot.maxs.(i)
  done

let add_stage w a i =
  f_obj w stages.(i) (fun () ->
      f_int w "executions" a.counts.(i);
      f_obj w "outcomes" (fun () ->
          if i < 2 then Array.iteri (fun j name -> f_int w name a.counts.(6 + (5 * i) + j)) cell_names
          else begin
            f_int w "true" a.counts.(16 + (2 * (i - 2)));
            f_int w "false" a.counts.(17 + (2 * (i - 2)))
          end);
      f_int w "selected" a.selected.(i);
      f_int w "reached" a.reached.(i);
      f_int w "aborted" a.aborted.(i);
      f_int w "zeros" a.zeros.(i);
      f_int w "negatives" a.negatives.(i);
      f_num w "sum_s" a.sums.(i);
      f_num w "sumsq_s" a.sumsqs.(i);
      if a.reached.(i) - a.aborted.(i) > 0 then begin f_num w "min_s" a.mins.(i); f_num w "max_s" a.maxs.(i) end
      else begin f_null w "min_s"; f_null w "max_s" end)

let add_acc w a =
  f_int w "visits" a.visits.(0);
  f_obj w "stages" (fun () -> for i = 0 to n_stages - 1 do add_stage w a i done)

(* ---------------------------------------------------------------- the activation and the sampler *)

let counting = ref false
let active = ref false
let active_name = ref ""
let active_pos = ref 0
let batch_index = ref 0

(* The private sampler: a [Random.State.t] of its own, made from the seed at each activation, so the
   application's [Random] is never drawn from. *)
let rng = ref (Random.State.make [| 0 |])

(* The visits until the next selected one, that one included: 1 selects the next visit. *)
let skip = Array.make 1 1

(* A uniform draw of (0, 1]: 1 minus [Random.State.float]'s [0, 1), drawn again in the case where its
   rounding gives 1. *)
let rec uniform_open () =
  let u = 1.0 -. Random.State.float !rng 1.0 in
  if u > 0.0 then u else uniform_open ()

(* The gap to the next selected visit: a geometric draw of mean q on 1, 2, ... (inversion of a
   uniform draw); exactly 1 when q = 1.  A gap outside 1 to [counter_max] is a fault, and the gap is
   1. *)
let next_gap () =
  if q = 1 then 1
  else begin
    let g = 1.0 +. Float.floor (Float.log (uniform_open ()) /. log_keep) in
    if g >= 1.0 && g <= float_of_int counter_max then int_of_float g
    else begin note_fault "a sampler gap outside 1 to counter_max"; 1 end
  end

(* The batch closes: its counts are copied and reset and the totals take them, then its line is
   written from the copy.  All of it runs inside the boundary, and nothing before the line allocates:
   a fault loses at most the line, and the checker goes on. *)
let close_batch_now () =
  copy_acc batch snapshot;
  reset_acc batch;
  accumulate ();
  let index = !batch_index in
  incr batch_index;
  line "batch" (fun w -> f_int w "index" index; add_acc w snapshot)

let close_batch () = shielded close_batch_now

let select () =
  let k = Random.State.int !rng n_stages in
  skip.(0) <- next_gap ();
  batch.selected.(k) <- batch.selected.(k) + 1;
  k

let visit () =
  if !observing then note_fault "a guard visit while the observer was writing a line";
  if batch.visits.(0) >= batch_visits then close_batch ();
  batch.visits.(0) <- batch.visits.(0) + 1;
  let s = skip.(0) in
  if s > 1 then begin skip.(0) <- s - 1; -1 end else select ()

(* ---------------------------------------------------------------- the timed operation *)

(* The no-op that the empty mode brackets: one call through a closure, as [f ()] is. *)
let noop : unit -> unit = Sys.opaque_identity (fun () -> ())

(* A completed sample of stage [k]: it is reached, and its duration counted.  [reached] is counted only
   here and with an aborted sample, so a sample is either completed or aborted, and a stage's
   completed samples are [reached - aborted]. *)
let record k d =
  let a = batch in
  a.reached.(k) <- a.reached.(k) + 1;
  if d = 0.0 then a.zeros.(k) <- a.zeros.(k) + 1
  else if d < 0.0 then a.negatives.(k) <- a.negatives.(k) + 1;
  a.sums.(k) <- a.sums.(k) +. d;
  a.sumsqs.(k) <- a.sumsqs.(k) +. (d *. d);
  if d < a.mins.(k) then a.mins.(k) <- d;
  if d > a.maxs.(k) then a.maxs.(k) <- d

let measure k f =
  if empty_mode then begin
    let t0 = Sys.time () in
    noop ();
    let t1 = Sys.time () in
    record k (t1 -. t0);
    f ()
  end
  else begin
    let t0 = Sys.time () in
    match f () with
    | r ->
      let t1 = Sys.time () in
      record k (t1 -. t0);
      r
    | exception e ->
      let bt = Printexc.get_raw_backtrace () in
      batch.reached.(k) <- batch.reached.(k) + 1;
      batch.aborted.(k) <- batch.aborted.(k) + 1;
      Printexc.raise_with_backtrace e bt
  end

(* ---------------------------------------------------------------- the header *)

type calibration = {
  resolution : float;  (* infinity: no step seen *)
  changes : int;
  reads : int;
  b_sum : float;
  b_sumsq : float;
  b_zeros : int;
  b_min : float;
  b_max : float;
}

let calibrate () =
  let reads = ref 0 and changes = ref 0 and best = ref infinity in
  let prev = ref (Sys.time ()) in
  while !changes < resolution_changes && !reads < resolution_reads do
    let t = Sys.time () in
    incr reads;
    if t <> !prev then begin
      let d = t -. !prev in
      if d > 0.0 && d < !best then best := d;
      incr changes;
      prev := t
    end
  done;
  let sum = ref 0.0 and sumsq = ref 0.0 and zeros = ref 0 in
  let mn = ref infinity and mx = ref neg_infinity in
  for _ = 1 to bracket_n do
    let t0 = Sys.time () in
    noop ();
    let t1 = Sys.time () in
    let d = t1 -. t0 in
    sum := !sum +. d;
    sumsq := !sumsq +. (d *. d);
    if d = 0.0 then incr zeros;
    if d < !mn then mn := d;
    if d > !mx then mx := d
  done;
  { resolution = !best; changes = !changes; reads = !reads; b_sum = !sum; b_sumsq = !sumsq;
    b_zeros = !zeros; b_min = !mn; b_max = !mx }

let header_written = ref false

let writer digest =
  match config with
  | None -> ()
  | Some c ->
    if !header_written then note_fault "a second writer call"
    else begin
      header_written := true;
      let cal = calibrate () in
      line "header" (fun w ->
          f_str w "mode" (mode_name c.mode);
          f_int w "seed" c.seed;
          f_int w "q" c.q;
          f_opt_str w "target" c.target;
          f_strs w "stages" stages;
          f_int w "batch_visits" batch_visits;
          f_int w "counter_max" counter_max;
          f_str w "writer" digest;
          f_int w "pid" (Unix.getpid ());
          f_str w "ocaml" Sys.ocaml_version;
          f_str w "executable" Sys.executable_name;
          f_str w "clock" "Sys.time";
          f_obj w "calibration" (fun () ->
              if Float.is_finite cal.resolution then f_num w "resolution_s" cal.resolution
              else f_null w "resolution_s";
              f_int w "changes" cal.changes;
              f_int w "reads" cal.reads;
              f_obj w "bracket" (fun () ->
                  f_int w "n" bracket_n;
                  f_num w "sum_s" cal.b_sum;
                  f_num w "sumsq_s" cal.b_sumsq;
                  f_int w "zeros" cal.b_zeros;
                  f_num w "min_s" cal.b_min;
                  f_num w "max_s" cal.b_max)))
    end

(* ---------------------------------------------------------------- declarations *)

(* The open activation ends: no visit is counted after this, the last batch closes (a partial one is
   kept; an empty one is not written), and the [decl-end] line gives the totals. *)
let terminal ~completed ~result =
  counting := false;
  active := false;
  if batch.visits.(0) > 0 then close_batch ();
  let name = !active_name and pos = !active_pos in
  line "decl-end" (fun w ->
      f_str w "name" name;
      f_int w "pos" pos;
      f_bool w "completed" completed;
      f_opt_str w "result" result;
      f_int w "batches" !batch_index;
      f_obj w "totals" (fun () -> add_acc w totals);
      f_int w "faults" !faults;
      f_opt_str w "fault" !first_fault;
      f_bool w "overflow" !overflow)

let decl_start name pos =
  match config with
  | Some c when c.mode <> Off ->
    if !active then terminal ~completed:false ~result:None;
    if target = Some name then begin
      active := true;
      active_name := name;
      active_pos := pos;
      batch_index := 0;
      overflow := false;
      reset_acc batch;
      reset_acc totals;
      rng := Random.State.make [| seed |];
      skip.(0) <- next_gap ();
      line "decl-start" (fun w -> f_str w "name" name; f_int w "pos" pos);
      counting := true
    end
  | _ -> ()

let decl_end name pos ok =
  if !active && String.equal name !active_name && pos = !active_pos then
    terminal ~completed:true ~result:(Some (if ok then "ok" else "error"))

let preset_totals v =
  if !active then begin
    Array.fill totals.counts 0 n_counts v;
    totals.visits.(0) <- v;
    List.iter (fun x -> Array.fill x 0 n_stages v)
      [ totals.selected; totals.reached; totals.aborted; totals.zeros; totals.negatives ]
  end

(* A process that ends while the target is open (no [decl_end]: an exception ended its check) prints
   the activation's end with [completed] false.  A process killed at a cap prints nothing more. *)
let () =
  match config with
  | Some c when c.mode <> Off ->
    at_exit (fun () -> if !active then terminal ~completed:false ~result:None)
  | _ -> ()
