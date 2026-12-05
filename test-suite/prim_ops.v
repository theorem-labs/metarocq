(** Reduction of primitive operations.

    The verified checker reduces an application of a registered primitive operation whose
    arguments are all primitive literals to the value the operation computes: for an operation
    [c] of arity [n] registered in the environment's retroknowledge,

      c l_1 … l_n  ~>  v      when every l_i is a literal of the tag the operation expects
                              and the operation's denotation returns v,

    read back as a literal for an integer result and as the registered constructor of [bool] for a
    boolean one. This mirrors the kernel, which fires a primitive only when it is saturated and
    every argument is a value, and leaves an unsaturated or stuck application alone.

    Part A reproduces computations of the kind that occur in reflexive proofs over hexadecimal
    memory images: the byte count of a chunk, the bounds and nybble tests of a byte decoder, the
    little-endian composition of a word, the bounds of a list of segments, and a count of words
    scaled to bytes and back. Part B pins each operation at its boundary cases, and its separators
    refuse a table entry that maps one operation onto another of its type: [leb] onto [ltb] and
    back, [lsl] onto [lsr] and back, and [add], [mul] or [div] onto any of the eight operations of
    the table of type [int -> int -> int]. Part C contains the operations that are *not* registered:
    they must stay axioms, so their [Fail] must keep holding. Part D checks conversion: applications
    that conversion decides by firing both sides, applications that beta reduction makes saturated
    or whose arguments must reduce first, and unsaturated or stuck applications, which must stay as
    they are. Parts E and F record two known completeness gaps, positivity and the guard through a
    primitive operation; their [Fail] must keep holding.

    Each [MetaRocq SafeCheck] prints "Environment is well-formed …" when it succeeds. Each
    [Fail MetaRocq SafeCheck] has an [(* expect: … *)] comment just before it, and
    [check_fail_messages.sh] checks that the refusal [rocq repl] prints for it holds that text. *)

From MetaRocq.Template Require Import Loader.
From MetaRocq.SafeCheckerPlugin Require Import Loader.
From Stdlib Require Import ZArith.
From Stdlib Require List.
From Corelib Require Import BinNums IntDef PrimInt63 Uint63Axioms PrimString.
Local Open Scope uint63_scope.

(** A hexadecimal chunk, the shape in which memory images store segment bytes. *)
Definition po_seg : PrimString.string := "0a1b2c"%pstring.

(** ** Part A — the computations of reflexive proofs over memory images *)

(** The byte count of a chunk: [PrimString.length], then [Uint63Axioms.to_Z], whose [is_even]
    test calls [eqb (land i 1) 0] once per bit — a redex whose arguments are not literals, so
    the checker must reduce arguments before it can fire. *)
Definition po_chunk_bytes
  : Z.eqb (Uint63Axioms.to_Z (PrimString.length po_seg)) (Zpos (xO (xI xH))) = true
  := eq_refl.
MetaRocq SafeCheck po_chunk_bytes.

(** The bounds test of a byte decoder and a nybble test: [of_Z] (which calls [lsl] and [lor]),
    [length], [ltb], [eqb], [sub], [get] and [leb]. *)
Definition po_in_bounds (s : PrimString.string) (ci1 : int) : bool :=
  orb (PrimInt63.ltb ci1 (PrimString.length s))
      (PrimInt63.eqb ci1 (PrimInt63.sub (PrimString.length s) 1)).
Definition po_is_hex (c : int) : bool :=
  orb (andb (PrimInt63.leb 48 c) (PrimInt63.leb c 57))
      (andb (PrimInt63.leb 97 c) (PrimInt63.leb c 102)).
Definition po_decode_ok
  : andb (po_in_bounds po_seg (Uint63Axioms.of_Z (Zpos (xI xH))))
         (po_is_hex (PrimString.get po_seg (Uint63Axioms.of_Z (Zpos (xI xH))))) = true
  := eq_refl.
MetaRocq SafeCheck po_decode_ok.

(** One decoded byte compared with a constant. *)
Definition po_z48 : Z := Zpos (xO (xO (xO (xO (xI xH))))).   (* 48, the character '0' *)
Definition po_nybble (c : int) : Z := Z.sub (Uint63Axioms.to_Z c) po_z48.
Definition po_byte_digit : Z.eqb (po_nybble (PrimString.get po_seg 2)) (Zpos xH) = true
  := eq_refl.
MetaRocq SafeCheck po_byte_digit.

(** A little-endian word composed from two decoded bytes, as an instruction fetch does. *)
Definition po_hexval (c : int) : Z :=
  if andb (PrimInt63.leb 48 c) (PrimInt63.leb c 57)
  then (Uint63Axioms.to_Z c - 48)%Z else (Uint63Axioms.to_Z c - 87)%Z.
Definition po_byte_at (s : PrimString.string) (i : Z) : option Z :=
  let ci  := Uint63Axioms.of_Z (2 * i)%Z in
  let ci1 := Uint63Axioms.of_Z (2 * i + 1)%Z in
  if po_in_bounds s ci1
  then Some (po_hexval (PrimString.get s ci) * 16 + po_hexval (PrimString.get s ci1))%Z
  else None.
Definition po_word2 (s : PrimString.string) : option Z :=
  match po_byte_at s 0, po_byte_at s 1 with
  | Some b0, Some b1 => Some (b0 + 256 * b1)%Z
  | _, _ => None
  end.
Definition po_fetch_word
  : (match po_word2 po_seg with Some w => Z.eqb w 6922 | None => false end) = true
  := eq_refl.   (* bytes 0x0a and 0x1b, little-endian: 10 + 256 * 27 *)
MetaRocq SafeCheck po_fetch_word.

(** A list of segments, each a start and a length, every one of which must end within a
    bound: [add] computes each end and [leb] compares it with the bound, once per segment. *)
Definition po_segments : list (int * int) := (0, 4) :: (4, 8) :: (12, 4) :: nil.
Definition po_segment_fits (bound : int) (sg : int * int) : bool :=
  PrimInt63.leb (PrimInt63.add (fst sg) (snd sg)) bound.
Definition po_segments_fit : List.forallb (po_segment_fits 16) po_segments = true
  := eq_refl.
MetaRocq SafeCheck po_segments_fit.

(** A count of words scaled to bytes and back: [mul] and [div] in one computation. *)
Definition po_mul_div : PrimInt63.eqb (PrimInt63.div (PrimInt63.mul 300 8) 8) 300 = true
  := eq_refl.
MetaRocq SafeCheck po_mul_div.

(** ** Part B — boundary cases and separators, one per operation *)

Definition po_eq_refl_args : PrimInt63.eqb 7 7 = true := eq_refl.
Definition po_leb_equal    : PrimInt63.leb 2 2 = true := eq_refl.   (* separates leb from ltb *)
Definition po_ltb_equal    : PrimInt63.ltb 2 2 = false := eq_refl.  (* separates ltb from leb *)
Definition po_ltb_unsigned : PrimInt63.ltb 0 Uint63Axioms.max_int = true := eq_refl.
Definition po_leb_unsigned : PrimInt63.leb Uint63Axioms.max_int 0 = false := eq_refl.
Definition po_sub_wraps    : PrimInt63.eqb (PrimInt63.sub 0 1) Uint63Axioms.max_int = true
  := eq_refl.
Definition po_land_masks   : PrimInt63.eqb (PrimInt63.land 6 3) 2 = true := eq_refl.
Definition po_lor_sets     : PrimInt63.eqb (PrimInt63.lor 6 3) 7 = true := eq_refl.
Definition po_lsl_63       : PrimInt63.eqb (PrimInt63.lsl 1 63) 0 = true := eq_refl.
Definition po_lsr_63       : PrimInt63.eqb (PrimInt63.lsr Uint63Axioms.max_int 63) 0 = true
  := eq_refl.
(* The two shift-by-63 cases hold of both shifts, so they do not separate lsl from lsr; these do. *)
Definition po_lsl_shifts   : PrimInt63.eqb (PrimInt63.lsl 1 1) 2 = true := eq_refl.
Definition po_lsr_shifts   : PrimInt63.eqb (PrimInt63.lsr 2 1) 1 = true := eq_refl.
Definition po_get_out_of_range : PrimInt63.eqb (PrimString.get po_seg 100) 0 = true := eq_refl.
Definition po_length_empty : PrimInt63.eqb (PrimString.length ""%pstring) 0 = true := eq_refl.
MetaRocq SafeCheck po_eq_refl_args.
MetaRocq SafeCheck po_leb_equal.
MetaRocq SafeCheck po_ltb_equal.
MetaRocq SafeCheck po_ltb_unsigned.
MetaRocq SafeCheck po_leb_unsigned.
MetaRocq SafeCheck po_sub_wraps.
MetaRocq SafeCheck po_land_masks.
MetaRocq SafeCheck po_lor_sets.
MetaRocq SafeCheck po_lsl_63.
MetaRocq SafeCheck po_lsr_63.
MetaRocq SafeCheck po_get_out_of_range.
MetaRocq SafeCheck po_lsl_shifts.
MetaRocq SafeCheck po_lsr_shifts.
MetaRocq SafeCheck po_length_empty.

(** [add] and [mul] at zero, one below the limit, at the limit and past it; [div] by zero,
    at zero, one below the limit and at the limit.  [M] is [max_int], 2^63 - 1. *)
Definition po_add_zero      : PrimInt63.eqb (PrimInt63.add 0 0) 0 = true := eq_refl.
Definition po_add_zero_r    : PrimInt63.eqb (PrimInt63.add 5 0) 5 = true := eq_refl.
Definition po_add_below_max
  : PrimInt63.eqb (PrimInt63.add 9223372036854775805 1) 9223372036854775806 = true := eq_refl.
Definition po_add_to_max
  : PrimInt63.eqb (PrimInt63.add 9223372036854775806 1) Uint63Axioms.max_int = true := eq_refl.
Definition po_add_wraps     : PrimInt63.eqb (PrimInt63.add Uint63Axioms.max_int 1) 0 = true
  := eq_refl.
Definition po_add_max_max
  : PrimInt63.eqb (PrimInt63.add Uint63Axioms.max_int Uint63Axioms.max_int)
      9223372036854775806 = true := eq_refl.
Definition po_mul_zero      : PrimInt63.eqb (PrimInt63.mul 0 Uint63Axioms.max_int) 0 = true
  := eq_refl.
Definition po_mul_zero_r    : PrimInt63.eqb (PrimInt63.mul 7 0) 0 = true := eq_refl.
Definition po_mul_below_max
  : PrimInt63.eqb (PrimInt63.mul 3074457345618258602 3) 9223372036854775806 = true := eq_refl.
Definition po_mul_max_one
  : PrimInt63.eqb (PrimInt63.mul Uint63Axioms.max_int 1) Uint63Axioms.max_int = true := eq_refl.
Definition po_mul_wraps     : PrimInt63.eqb (PrimInt63.mul 4611686018427387904 2) 0 = true
  := eq_refl.
Definition po_mul_max_two
  : PrimInt63.eqb (PrimInt63.mul Uint63Axioms.max_int 2) 9223372036854775806 = true := eq_refl.
(* Rocq's [div] by zero is zero. *)
Definition po_div_by_zero   : PrimInt63.eqb (PrimInt63.div 7 0) 0 = true := eq_refl.
Definition po_div_zero_zero : PrimInt63.eqb (PrimInt63.div 0 0) 0 = true := eq_refl.
Definition po_div_zero      : PrimInt63.eqb (PrimInt63.div 0 7) 0 = true := eq_refl.
Definition po_div_below_max
  : PrimInt63.eqb (PrimInt63.div 9223372036854775806 Uint63Axioms.max_int) 0 = true := eq_refl.
Definition po_div_max_max
  : PrimInt63.eqb (PrimInt63.div Uint63Axioms.max_int Uint63Axioms.max_int) 1 = true := eq_refl.
Definition po_div_max_one
  : PrimInt63.eqb (PrimInt63.div Uint63Axioms.max_int 1) Uint63Axioms.max_int = true := eq_refl.
(* [div] is unsigned: [divs M 2] is 0, since [M] is -1 as a signed integer.  An unsigned
   quotient is never above its dividend, so [div] has no wrap to pin. *)
Definition po_div_unsigned
  : PrimInt63.eqb (PrimInt63.div Uint63Axioms.max_int 2) 4611686018427387903 = true := eq_refl.
MetaRocq SafeCheck po_add_zero.
MetaRocq SafeCheck po_add_zero_r.
MetaRocq SafeCheck po_add_below_max.
MetaRocq SafeCheck po_add_to_max.
MetaRocq SafeCheck po_add_wraps.
MetaRocq SafeCheck po_add_max_max.
MetaRocq SafeCheck po_mul_zero.
MetaRocq SafeCheck po_mul_zero_r.
MetaRocq SafeCheck po_mul_below_max.
MetaRocq SafeCheck po_mul_max_one.
MetaRocq SafeCheck po_mul_wraps.
MetaRocq SafeCheck po_mul_max_two.
MetaRocq SafeCheck po_div_by_zero.
MetaRocq SafeCheck po_div_zero_zero.
MetaRocq SafeCheck po_div_zero.
MetaRocq SafeCheck po_div_below_max.
MetaRocq SafeCheck po_div_max_max.
MetaRocq SafeCheck po_div_max_one.
MetaRocq SafeCheck po_div_unsigned.

(** The separators of the eight operations of the table of type [int -> int -> int]: on the
    arguments 7 and 2 they give eight different values (add 9, mul 14, div 3, land 2, lor 7,
    lsl 28, lsr 1, sub 5), so an entry that maps one of [add], [mul] and [div] onto another
    of them is refused here.  (6 and 3 would not separate: [div 6 3] and [land 6 3] are both 2.) *)
Definition po_add_sep : PrimInt63.eqb (PrimInt63.add 7 2) 9 = true := eq_refl.
Definition po_mul_sep : PrimInt63.eqb (PrimInt63.mul 7 2) 14 = true := eq_refl.
Definition po_div_sep : PrimInt63.eqb (PrimInt63.div 7 2) 3 = true := eq_refl.
MetaRocq SafeCheck po_add_sep.
MetaRocq SafeCheck po_mul_sep.
MetaRocq SafeCheck po_div_sep.

(** ** Part C — operations that are not registered must stay axioms

    The operations below are outside the operation table, so the checker must refuse these,
    exactly as it refuses every primitive application of an unregistered operation. [lxor],
    [ltsb] and [asr] are integer operations of the table's shapes; [mod] and [divs] are the
    neighbours of [div] (each row is true under [div] too, so an entry that maps either onto
    [Int63div] would be accepted); [PrimInt63.compare], and [PrimString.compare], [make] and
    [sub], need a [comparison] or a string result, which the table does not have. An acceptance
    here means an entry of the table maps a kernel operation that the table does not contain.
    Expected message: "Type error: Types are not convertible". *)

Definition po_unregistered_lxor : PrimInt63.eqb (PrimInt63.lxor 6 3) 5 = true := eq_refl.
Definition po_unregistered_ltsb : PrimInt63.ltsb Uint63Axioms.max_int 0 = true := eq_refl.
Definition po_unregistered_asr
  : PrimInt63.eqb (PrimInt63.asr Uint63Axioms.max_int 1) Uint63Axioms.max_int = true := eq_refl.
(* expect: Types are not convertible *)
Fail MetaRocq SafeCheck po_unregistered_lxor.
(* expect: Types are not convertible *)
Fail MetaRocq SafeCheck po_unregistered_ltsb.
(* expect: Types are not convertible *)
Fail MetaRocq SafeCheck po_unregistered_asr.

Definition po_unregistered_mod : PrimInt63.ltb (PrimInt63.mod 7 2) 4 = true := eq_refl.
Definition po_unregistered_divs : PrimInt63.eqb (PrimInt63.divs 6 3) 2 = true := eq_refl.
Definition po_unregistered_compare : PrimInt63.compare 1 2 = Lt := eq_refl.
Definition po_unregistered_str_compare : PrimString.compare "a"%pstring "b"%pstring = Lt
  := eq_refl.
Definition po_unregistered_str_make
  : PrimInt63.eqb (PrimString.length (PrimString.make 3 97)) 3 = true := eq_refl.
Definition po_unregistered_str_sub
  : PrimInt63.eqb (PrimString.length (PrimString.sub "abc"%pstring 1 1)) 1 = true := eq_refl.
(* expect: Types are not convertible *)
Fail MetaRocq SafeCheck po_unregistered_mod.
(* expect: Types are not convertible *)
Fail MetaRocq SafeCheck po_unregistered_divs.
(* expect: Types are not convertible *)
Fail MetaRocq SafeCheck po_unregistered_compare.
(* expect: Types are not convertible *)
Fail MetaRocq SafeCheck po_unregistered_str_compare.
(* expect: Types are not convertible *)
Fail MetaRocq SafeCheck po_unregistered_str_make.
(* expect: Types are not convertible *)
Fail MetaRocq SafeCheck po_unregistered_str_sub.

(** ** Part D — conversion, saturation and stuck applications *)

(** Two applications of operations that are not syntactically equal, which conversion must
    decide by firing both sides. *)
Definition po_conv_same_op : PrimInt63.eqb 1 2 = PrimInt63.eqb 2 1 := eq_refl.
Definition po_conv_diff_op : PrimInt63.eqb 1 1 = PrimInt63.leb 1 1 := eq_refl.
MetaRocq SafeCheck po_conv_same_op.
MetaRocq SafeCheck po_conv_diff_op.

(** An application that beta-reduction makes saturated. *)
Definition po_saturated_by_beta : (fun f : int -> bool => f 2) (PrimInt63.eqb 1) = false
  := eq_refl.
MetaRocq SafeCheck po_saturated_by_beta.

(** A saturated application one of whose arguments is a beta redex.  The
    argument is neither neutral nor a literal, so the machine must reduce it
    before the operation can fire: a weak-head normal form here would make the
    whole term stuck although it computes to [false]. *)
Definition po_beta_arg : PrimInt63.eqb ((fun x : int => x) 1) 2 = false := eq_refl.
MetaRocq SafeCheck po_beta_arg.

(** An application stuck on a variable stays convertible to itself, and to nothing else. *)
Definition po_stuck_reflexive : forall x : int, PrimInt63.eqb x 1 = PrimInt63.eqb x 1
  := fun x => eq_refl.
MetaRocq SafeCheck po_stuck_reflexive.

(** No computation at all: accepted before and after the rule exists. *)
Definition po_no_computation (x : int) : PrimInt63.eqb x x = PrimInt63.eqb x x := eq_refl.
MetaRocq SafeCheck po_no_computation.

(** [add], [mul] and [div] applied to one argument: an unsaturated application is a weak-head
    normal form, convertible to itself. *)
Definition po_unsat_add : PrimInt63.add 1 = PrimInt63.add 1 := eq_refl.
Definition po_unsat_mul : PrimInt63.mul 1 = PrimInt63.mul 1 := eq_refl.
Definition po_unsat_div : PrimInt63.div 1 = PrimInt63.div 1 := eq_refl.
MetaRocq SafeCheck po_unsat_add.
MetaRocq SafeCheck po_unsat_mul.
MetaRocq SafeCheck po_unsat_div.

(** The same three stuck on a variable. *)
Definition po_stuck_add : forall x : int, PrimInt63.add x 1 = PrimInt63.add x 1
  := fun x => eq_refl.
Definition po_stuck_mul : forall x : int, PrimInt63.mul x 1 = PrimInt63.mul x 1
  := fun x => eq_refl.
Definition po_stuck_div : forall x : int, PrimInt63.div x 1 = PrimInt63.div x 1
  := fun x => eq_refl.
MetaRocq SafeCheck po_stuck_add.
MetaRocq SafeCheck po_stuck_mul.
MetaRocq SafeCheck po_stuck_div.

(** The same three with an argument that must reduce first: a beta redex, a [sub], and an
    [add] beside an [lsl]. *)
Definition po_add_beta_arg : PrimInt63.eqb (PrimInt63.add ((fun x : int => x) 7) 2) 9 = true
  := eq_refl.
Definition po_mul_sub_arg : PrimInt63.eqb (PrimInt63.mul (PrimInt63.sub 9 2) 2) 14 = true
  := eq_refl.
Definition po_div_op_args
  : PrimInt63.eqb (PrimInt63.div (PrimInt63.add 5 2) (PrimInt63.lsl 1 1)) 3 = true := eq_refl.
MetaRocq SafeCheck po_add_beta_arg.
MetaRocq SafeCheck po_mul_sub_arg.
MetaRocq SafeCheck po_div_op_args.

(** ** Part E — a known completeness gap: positivity through a primitive operation

    The positivity checker reduces a constructor argument type with its own weak-head
    machine, [whd_fuel] (safechecker/theories/PCUICPositivityCheck.v), and that machine
    *refuses* when it meets a registered primitive operation instead of firing it. That
    is sound and costs only completeness: positivity is refused for a constructor argument
    whose weak-head reduction has to pass through an operation, although Rocq's kernel,
    which fires the operation inside [whd_all], accepts the same declaration.

    The two inductives below differ in one thing only. Both use the shape that
    test-suite/positivity_red.v already accepts as [pr_iota]: an argument type that
    reaches the block by reducing a match. In [po_pos_ctl] the scrutinee is the
    constructor [true]; in [po_pos_gap] it is [eqb 1 1], which is [true] only once the
    operation fires. So the control's acceptance shows that positivity reduces this
    shape, and the gap's refusal is then due to the operation and nothing else. Rocq's
    kernel accepts both.

    The [Fail] is expected. It must keep holding until someone makes [whd_fuel] fire
    registered operations. When it stops holding, that change has landed, and this case
    must be moved to the accepted side on purpose, not silently. *)

Definition po_pos_sel (b : bool) (X : Set) : Set := if b then X else nat.

Inductive po_pos_ctl : Set := po_pos_ctl_c : po_pos_sel true po_pos_ctl -> po_pos_ctl.
MetaRocq SafeCheck po_pos_ctl.

Inductive po_pos_gap : Set :=
  po_pos_gap_c : po_pos_sel (PrimInt63.eqb 1 1) po_pos_gap -> po_pos_gap.
(* expect: Positivity: *)
Fail MetaRocq SafeCheck po_pos_gap.

(** ** Part F — a known completeness gap: the guard through a primitive operation

    The same gap in the guard checker.  Rocq's kernel checks guardedness with
    [whd_all] (kernel/inductive.ml), which fires a saturated primitive operation, so it
    accepts [po_guard_gap]: the recursive argument [if eqb 0 0 then m else n] reduces
    to the subterm [m].  MetaRocq's guard reduces with its own stepper
    (pcuic/theories/PCUICGuardReduce.v), which does not fire operations, so the call
    is not seen to be on a subterm.  [po_guard_ctl] is the same fixpoint with the
    constructor [true] in place of [eqb 0 0]; its acceptance shows that the guard
    reduces this shape, so the gap's refusal is due to the operation alone.

    The [Fail] is expected, under the same rule as Part E. *)

Fixpoint po_guard_ctl (n : nat) : nat :=
  match n with O => O | S m => po_guard_ctl (if true then m else n) end.
MetaRocq SafeCheck po_guard_ctl.

Fixpoint po_guard_gap (n : nat) : nat :=
  match n with O => O | S m => po_guard_gap (if PrimInt63.eqb 0 0 then m else n) end.
(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck po_guard_gap.
