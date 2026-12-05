(* Distributed under the terms of the MIT license. *)
(** * The operation table, from each kernel primitive to its entry

    [Quoter.prim_op_of_kernel] decides which kernel primitives the quoted
    retroknowledge registers, and [Retroknowledge.prim_op_of] reads the table.
    The witness below names every constant that Corelib declares with
    [Primitive] in [PrimInt63], [PrimString], [PrimFloat] and [PrimArray]
    (at Rocq e2bcbced, 31, 8, 20 and 8 such declarations, the four types and
    the two [max_length] constants included; in the Rocq source tree,
    [grep -cE '^Primitive' theories/Corelib/Numbers/Cyclic/Int63/PrimInt63.v
    theories/Corelib/Strings/PrimString.v theories/Corelib/Floats/PrimFloat.v
    theories/Corelib/Array/PrimArray.v] prints those four counts).  The witness
    is quoted once, and for each constant the table is read by its kername.

    The table holds exactly thirteen operations: [eqb], [ltb], [leb], [land],
    [lor], [lsl], [lsr], [sub], [add], [mul] and [div] of [PrimInt63], and
    [length] and [get] of [PrimString].  Every other primitive has no entry,
    among them [PrimInt63.compare] and [PrimString.compare], [make] and [sub],
    whose results need shapes the table does not have yet.

    This file reads the table through the quoter of [MetaRocq Quote Recursively]
    ([Constr_quoter]).  SafeCheck's own quoter ([Ast_quoter]) shares
    [prim_op_of_kernel]; its mapping of each entry is held by the SafeCheck
    rows of [prim_ops.v]. *)

From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Kernames Primitive PrimitiveOps.
From MetaRocq.Template Require Import All Loader.
From Corelib Require PrimInt63 PrimString PrimFloat PrimArray.

(** Every [Primitive] constant of the four files: the operations, the types and
    the two [max_length] constants. *)
Definition pt_witness : unit :=
  let _ := PrimInt63.int in
  let _ := PrimInt63.lsl in let _ := PrimInt63.lsr in
  let _ := PrimInt63.land in let _ := PrimInt63.lor in let _ := PrimInt63.lxor in
  let _ := PrimInt63.asr in
  let _ := PrimInt63.add in let _ := PrimInt63.sub in
  let _ := PrimInt63.mul in let _ := PrimInt63.mulc in
  let _ := PrimInt63.div in let _ := PrimInt63.mod in
  let _ := PrimInt63.divs in let _ := PrimInt63.mods in
  let _ := PrimInt63.eqb in let _ := PrimInt63.ltb in let _ := PrimInt63.leb in
  let _ := PrimInt63.ltsb in let _ := PrimInt63.lesb in
  let _ := PrimInt63.addc in let _ := PrimInt63.addcarryc in
  let _ := PrimInt63.subc in let _ := PrimInt63.subcarryc in
  let _ := PrimInt63.diveucl in let _ := PrimInt63.diveucl_21 in
  let _ := PrimInt63.addmuldiv in
  let _ := PrimInt63.compare in let _ := PrimInt63.compares in
  let _ := PrimInt63.head0 in let _ := PrimInt63.tail0 in
  let _ := PrimString.string in let _ := PrimString.max_length in
  let _ := PrimString.make in let _ := PrimString.length in let _ := PrimString.get in
  let _ := PrimString.sub in let _ := PrimString.cat in let _ := PrimString.compare in
  let _ := PrimFloat.float in
  let _ := PrimFloat.classify in let _ := PrimFloat.abs in let _ := PrimFloat.sqrt in
  let _ := PrimFloat.opp in
  let _ := PrimFloat.eqb in let _ := PrimFloat.ltb in let _ := PrimFloat.leb in
  let _ := PrimFloat.compare in let _ := PrimFloat.Leibniz.eqb in
  let _ := PrimFloat.mul in let _ := PrimFloat.add in let _ := PrimFloat.sub in
  let _ := PrimFloat.div in
  let _ := PrimFloat.of_uint63 in let _ := PrimFloat.normfr_mantissa in
  let _ := PrimFloat.frshiftexp in let _ := PrimFloat.ldshiftexp in
  let _ := PrimFloat.next_up in let _ := PrimFloat.next_down in
  let _ := PrimArray.array in
  let _ := @PrimArray.make in let _ := @PrimArray.get in let _ := @PrimArray.default in
  let _ := @PrimArray.set in let _ := @PrimArray.length in let _ := @PrimArray.copy in
  let _ := PrimArray.max_length in
  tt.

MetaRocq Quote Recursively Definition pt_prog := pt_witness.

Definition pt_retro : Retroknowledge.t := Eval vm_compute in pt_prog.1.(Ast.Env.retroknowledge).

Definition pt_nokn : kername := (MPfile ["pt_nothing"], "pt_nothing").
Definition pt_cst_kn (t : Ast.term) : kername :=
  match t with Ast.tConst kn _ => kn | _ => pt_nokn end.

(** One row per constant: its kername and the entry the table must give it. *)
Definition pt_rows : list (kername × option prim_op) := Eval vm_compute in [
  (* Registered: the integer comparisons, bitwise operations and [sub]. *)
  (pt_cst_kn <% PrimInt63.eqb %>, Some Int63eq);
  (pt_cst_kn <% PrimInt63.ltb %>, Some Int63lt);
  (pt_cst_kn <% PrimInt63.leb %>, Some Int63le);
  (pt_cst_kn <% PrimInt63.land %>, Some Int63land);
  (pt_cst_kn <% PrimInt63.lor %>, Some Int63lor);
  (pt_cst_kn <% PrimInt63.lsl %>, Some Int63lsl);
  (pt_cst_kn <% PrimInt63.lsr %>, Some Int63lsr);
  (pt_cst_kn <% PrimInt63.sub %>, Some Int63sub);
  (* Registered: the string operations [length] and [get]. *)
  (pt_cst_kn <% PrimString.length %>, Some Stringlength);
  (pt_cst_kn <% PrimString.get %>, Some Stringget);
  (* Registered: integer [add], [mul] and [div]. *)
  (pt_cst_kn <% PrimInt63.add %>, Some Int63add);
  (pt_cst_kn <% PrimInt63.mul %>, Some Int63mul);
  (pt_cst_kn <% PrimInt63.div %>, Some Int63div);
  (* The operations that need a [comparison] or a string result. *)
  (pt_cst_kn <% PrimInt63.compare %>, None);
  (pt_cst_kn <% PrimString.compare %>, None);
  (pt_cst_kn <% PrimString.make %>, None);
  (pt_cst_kn <% PrimString.sub %>, None);
  (* Every other integer primitive, the type included. *)
  (pt_cst_kn <% PrimInt63.int %>, None);
  (pt_cst_kn <% PrimInt63.head0 %>, None);
  (pt_cst_kn <% PrimInt63.tail0 %>, None);
  (pt_cst_kn <% PrimInt63.mod %>, None);
  (pt_cst_kn <% PrimInt63.divs %>, None);
  (pt_cst_kn <% PrimInt63.mods %>, None);
  (pt_cst_kn <% PrimInt63.asr %>, None);
  (pt_cst_kn <% PrimInt63.lxor %>, None);
  (pt_cst_kn <% PrimInt63.addc %>, None);
  (pt_cst_kn <% PrimInt63.subc %>, None);
  (pt_cst_kn <% PrimInt63.addcarryc %>, None);
  (pt_cst_kn <% PrimInt63.subcarryc %>, None);
  (pt_cst_kn <% PrimInt63.mulc %>, None);
  (pt_cst_kn <% PrimInt63.diveucl %>, None);
  (pt_cst_kn <% PrimInt63.diveucl_21 %>, None);
  (pt_cst_kn <% PrimInt63.addmuldiv %>, None);
  (pt_cst_kn <% PrimInt63.ltsb %>, None);
  (pt_cst_kn <% PrimInt63.lesb %>, None);
  (pt_cst_kn <% PrimInt63.compares %>, None);
  (* The other string primitives. *)
  (pt_cst_kn <% PrimString.string %>, None);
  (pt_cst_kn <% PrimString.cat %>, None);
  (pt_cst_kn <% PrimString.max_length %>, None);
  (* Every float and array primitive. *)
  (pt_cst_kn <% PrimFloat.float %>, None);
  (pt_cst_kn <% PrimFloat.classify %>, None);
  (pt_cst_kn <% PrimFloat.abs %>, None);
  (pt_cst_kn <% PrimFloat.sqrt %>, None);
  (pt_cst_kn <% PrimFloat.opp %>, None);
  (pt_cst_kn <% PrimFloat.eqb %>, None);
  (pt_cst_kn <% PrimFloat.ltb %>, None);
  (pt_cst_kn <% PrimFloat.leb %>, None);
  (pt_cst_kn <% PrimFloat.compare %>, None);
  (pt_cst_kn <% PrimFloat.Leibniz.eqb %>, None);
  (pt_cst_kn <% PrimFloat.mul %>, None);
  (pt_cst_kn <% PrimFloat.add %>, None);
  (pt_cst_kn <% PrimFloat.sub %>, None);
  (pt_cst_kn <% PrimFloat.div %>, None);
  (pt_cst_kn <% PrimFloat.of_uint63 %>, None);
  (pt_cst_kn <% PrimFloat.normfr_mantissa %>, None);
  (pt_cst_kn <% PrimFloat.frshiftexp %>, None);
  (pt_cst_kn <% PrimFloat.ldshiftexp %>, None);
  (pt_cst_kn <% PrimFloat.next_up %>, None);
  (pt_cst_kn <% PrimFloat.next_down %>, None);
  (pt_cst_kn <% PrimArray.array %>, None);
  (pt_cst_kn <% @PrimArray.make %>, None);
  (pt_cst_kn <% @PrimArray.get %>, None);
  (pt_cst_kn <% @PrimArray.default %>, None);
  (pt_cst_kn <% @PrimArray.set %>, None);
  (pt_cst_kn <% @PrimArray.length %>, None);
  (pt_cst_kn <% @PrimArray.copy %>, None);
  (pt_cst_kn <% PrimArray.max_length %>, None)
].

(** All 67 constants are rows, each found by its kername, and no two rows share
    a kername: a row whose quote gave no constant would compare nothing. *)
Definition pt_rows_found_ok : bool := Eval vm_compute in
  Nat.eqb #|pt_rows| 67
  && forallb (fun r => negb (ReflectEq.eqb r.1 pt_nokn)) pt_rows
  && forallb (fun r => Nat.eqb #|filter (fun s => ReflectEq.eqb s.1 r.1) pt_rows| 1) pt_rows.
Print pt_rows_found_ok.
Definition pt_rows_found_holds : pt_rows_found_ok = true := eq_refl.

(** The rows whose entry in the quoted table is not the expected one: empty. *)
Definition pt_mismatches : list (kername × option prim_op) := Eval vm_compute in
  filter (fun r => negb (ReflectEq.eqb (Retroknowledge.prim_op_of pt_retro r.1) r.2)) pt_rows.
Print pt_mismatches.
Definition pt_mismatches_holds : pt_mismatches = [] := eq_refl.

(** The table has no entry beyond the rows: thirteen entries, each a row's. *)
Definition pt_table_size_ok : bool := Eval vm_compute in
  Nat.eqb #|pt_retro.(Retroknowledge.retro_ops)| 13.
Print pt_table_size_ok.
Definition pt_table_size_holds : pt_table_size_ok = true := eq_refl.
