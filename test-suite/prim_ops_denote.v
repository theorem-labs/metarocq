(* Distributed under the terms of the MIT license. *)
(** * The denotation of the integer operations [add], [mul] and [div]

    [prim_op_denote] computes each registered operation with Rocq's own
    primitive, and [info] gives its argument tags and result shape.  Each case
    below is closed by [reflexivity], so its expected value is the one Rocq's
    kernel computes for the primitive itself.

    The cases cover the two-integer application of each operation, every other
    arity (none, one, three arguments), a string where an integer is expected
    in either position, the operation's row of [info] and its [arity], the
    unsigned reading of [div], and the wrap of [add] and [mul] past [max_int].

    The three lemmas [prim_op_denote_args], [prim_op_denote_shape] and
    [prim_op_denote_total] are proved for every constructor in
    [common/theories/PrimitiveOps.v]: a constructor for which one of them does
    not close stops the build there. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Primitive PrimitiveOps.
From Corelib Require Import PrimInt63 Uint63Axioms PrimString.

Local Open Scope uint63_scope.

(** ** Two integers *)

Example pd_add_7_2 : prim_op_denote Int63add [LInt 7; LInt 2] = Some (RInt 9).
Proof. reflexivity. Qed.
Example pd_mul_7_2 : prim_op_denote Int63mul [LInt 7; LInt 2] = Some (RInt 14).
Proof. reflexivity. Qed.
Example pd_div_7_2 : prim_op_denote Int63div [LInt 7; LInt 2] = Some (RInt 3).
Proof. reflexivity. Qed.

(** ** No argument *)

Example pd_add_0args : prim_op_denote Int63add [] = None.
Proof. reflexivity. Qed.
Example pd_mul_0args : prim_op_denote Int63mul [] = None.
Proof. reflexivity. Qed.
Example pd_div_0args : prim_op_denote Int63div [] = None.
Proof. reflexivity. Qed.

(** ** One argument: one fewer than the arity *)

Example pd_add_1arg : prim_op_denote Int63add [LInt 7] = None.
Proof. reflexivity. Qed.
Example pd_mul_1arg : prim_op_denote Int63mul [LInt 7] = None.
Proof. reflexivity. Qed.
Example pd_div_1arg : prim_op_denote Int63div [LInt 7] = None.
Proof. reflexivity. Qed.

(** ** Three arguments: one more than the arity *)

Example pd_add_3args : prim_op_denote Int63add [LInt 7; LInt 2; LInt 1] = None.
Proof. reflexivity. Qed.
Example pd_mul_3args : prim_op_denote Int63mul [LInt 7; LInt 2; LInt 1] = None.
Proof. reflexivity. Qed.
Example pd_div_3args : prim_op_denote Int63div [LInt 7; LInt 2; LInt 1] = None.
Proof. reflexivity. Qed.

(** ** A string where an integer is expected *)

Example pd_add_str1 : prim_op_denote Int63add [LString "a"%pstring; LInt 2] = None.
Proof. reflexivity. Qed.
Example pd_mul_str1 : prim_op_denote Int63mul [LString "a"%pstring; LInt 2] = None.
Proof. reflexivity. Qed.
Example pd_div_str1 : prim_op_denote Int63div [LString "a"%pstring; LInt 2] = None.
Proof. reflexivity. Qed.

Example pd_add_str2 : prim_op_denote Int63add [LInt 7; LString "a"%pstring] = None.
Proof. reflexivity. Qed.
Example pd_mul_str2 : prim_op_denote Int63mul [LInt 7; LString "a"%pstring] = None.
Proof. reflexivity. Qed.
Example pd_div_str2 : prim_op_denote Int63div [LInt 7; LString "a"%pstring] = None.
Proof. reflexivity. Qed.

(** ** The row of [info], and the arity *)

Example pd_add_info : info Int63add = {| po_args := [primInt; primInt]; po_shape := SInt |}.
Proof. reflexivity. Qed.
Example pd_mul_info : info Int63mul = {| po_args := [primInt; primInt]; po_shape := SInt |}.
Proof. reflexivity. Qed.
Example pd_div_info : info Int63div = {| po_args := [primInt; primInt]; po_shape := SInt |}.
Proof. reflexivity. Qed.

Example pd_add_arity : arity Int63add = 2%nat.
Proof. reflexivity. Qed.
Example pd_mul_arity : arity Int63mul = 2%nat.
Proof. reflexivity. Qed.
Example pd_div_arity : arity Int63div = 2%nat.
Proof. reflexivity. Qed.

(** ** [div] is unsigned: [divs max_int 2] is [0], since [max_int] is [-1] as
    a signed integer. *)

Example pd_div_unsigned :
  prim_op_denote Int63div [LInt Uint63Axioms.max_int; LInt 2]
  = Some (RInt 4611686018427387903).
Proof. reflexivity. Qed.

(** ** A wrap past [max_int] *)

Example pd_add_wrap : prim_op_denote Int63add [LInt Uint63Axioms.max_int; LInt 1] = Some (RInt 0).
Proof. reflexivity. Qed.
Example pd_mul_wrap :
  prim_op_denote Int63mul [LInt Uint63Axioms.max_int; LInt 2]
  = Some (RInt 9223372036854775806).
Proof. reflexivity. Qed.
