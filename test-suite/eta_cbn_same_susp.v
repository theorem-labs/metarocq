(* Rows S1-S18 of BET-2428's same-suspension rule (plan v38, G1, "Current G1 action: a proved
   same-suspension rule"), on the Eta machine [PCUICCallByNeedEta].

   The rule: in the unequal-address arm of [cbn_conv_slot], the guard [cbn_susp_same a1 a2 s]
   answers [true] when both cells are suspensions with equal [nvals] and [goff], the same code ID
   ([cbn_same_id]) and environments that hold the same addresses position by position; the arm
   then answers [CbnCOk (true, rs, s)] without forcing either cell. Otherwise the arm makes F's
   tail call [cbn_conv_eval d lvl le x1 x2 rs s].

   Every row runs the machine's own functions by [vm_compute], for every abstract environment [X]
   (the rows never look it up), in the context [ss_Γ] of two assumptions. States are built only by
   [cbn_init], [cbn_alloc_now] and [cbn_collect]; S13 and S14 set the step count and the
   collector's room of such a state, nothing else. The fuel is [cbn_depth] unless a row sets
   another.

   - A fallback row states, as one equation, that the arm's whole result (answer, roots, state) is
     [cbn_conv_eval]'s on the same inputs, and names [cbn_conv_eval]'s outcome ([ss_outcome]).
     The two cells of a fallback row whose outcome is [SsFalse] evaluate to two different neutral
     variables, so an answer [true] there would claim two different variables convertible.
   - A true row states the exact result [CbnCOk (true, ss_rs, s)]: the input roots and state.

   The file has two parts. Part A holds at F as well: it names no symbol of the rule. Part B starts
   at the first use of [cbn_susp_same] (the definition [ss_guard]), so at F this file stops there
   and nowhere earlier. *)

From Stdlib Require Import BinPos BinNat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SafeChecker Require Import PCUICWfEnvEta PCUICCallByNeedEta.

(** * Part A: inputs, outcomes and the mutants' text; rows that hold at F too *)

(** The outcome of a comparison: [true], [false] ("this rule does not apply"), or a failure word. *)
Inductive ss_outcome := SsTrue | SsFalse | SsFail (w : cbn_why).

Definition ss_outcome_of (r : cbn_res (bool * list cbn_root * cbn_state)) : ss_outcome :=
  match r with
  | CbnCOk (true, _, _) => SsTrue
  | CbnCOk (false, _, _) => SsFalse
  | CbnCFail w => SsFail w
  end.

Definition ss_na : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.

(** Two assumptions: [cbn_gam 0] is the neutral variable at level 1, [cbn_gam 1] at level 0. *)
Definition ss_Γ : context := [vass ss_na (tSort sProp); vass ss_na (tSort sProp)].
Definition ss_nctx : nat := 2.

(** The current level: levels 2 to 19 are fresh variables, so the done cells' values below (levels
  10 to 13) are variables in scope, all different from the context's. *)
Definition ss_lvl : nat := 20.

(** The roots the caller holds; a true row returns them unchanged. *)
Definition ss_rs : list cbn_root := [CbnRSk []].

(** [tRel k] as the code of its own entry [k + 1], at the root path. *)
Definition ss_code (k : nat) : cbn_code := cbn_mkCode (cbn_key_of_succ_nat k) cbn_path_nil (tRel k).

(** A done cell holding the neutral variable at level [l]. *)
Definition ss_v (l : nat) : cbn_cell := CbnCDone (CbnVNeu (CbnNVar l) []).

(** The shared done cells [ss_x0], [ss_x1] and [ss_y] (levels 10, 11 and 12), allocated from
  [cbn_init]. *)
Definition ss_st_x0 := cbn_alloc_now (ss_v 10) cbn_init.
Definition ss_x0 : cbn_haddr := fst ss_st_x0.
Definition ss_st_x1 := cbn_alloc_now (ss_v 11) (snd ss_st_x0).
Definition ss_x1 : cbn_haddr := fst ss_st_x1.
Definition ss_st_y := cbn_alloc_now (ss_v 12) (snd ss_st_x1).
Definition ss_y : cbn_haddr := fst ss_st_y.
Definition ss_s0 : cbn_state := snd ss_st_y.

(** An input of the arm: two addresses and a state. [ss_pair_on s c1 c2] allocates [c1], then [c2],
  on [s]. *)
Definition ss_in : Type := cbn_haddr * cbn_haddr * cbn_state.
Definition ss_a1 (p : ss_in) : cbn_haddr := fst (fst p).
Definition ss_a2 (p : ss_in) : cbn_haddr := snd (fst p).
Definition ss_st (p : ss_in) : cbn_state := snd p.

Definition ss_pair_on (s : cbn_state) (c1 c2 : cbn_cell) : ss_in :=
  let (a1, s) := cbn_alloc_now c1 s in
  let (a2, s) := cbn_alloc_now c2 s in
  (a1, a2, s).

Definition ss_pair (c1 c2 : cbn_cell) : ss_in := ss_pair_on ss_s0 c1 c2.

(** [k] done cells (level 13), allocated in order on [s], as address slots. *)
Fixpoint ss_alloc_done (k : nat) (s : cbn_state) : list cbn_slot * cbn_state :=
  match k with
  | O => ([], s)
  | S k =>
    let (a, s) := cbn_alloc_now (ss_v 13) s in
    let (l, s) := ss_alloc_done k s in
    (CbnSAddr a :: l, s)
  end.

(** [k] copies of the address slot [a]. *)
Fixpoint ss_rep (a : cbn_haddr) (k : nat) : list cbn_slot :=
  match k with
  | O => []
  | S k => CbnSAddr a :: ss_rep a k
  end.

(** The state [s] with [n] steps left, or with the collector's room [r]: every other field is
  [s]'s. *)
Definition ss_with_steps (n : N) (s : cbn_state) : cbn_state :=
  cbn_mkState s.(cbn_st_heap) s.(cbn_st_next) s.(cbn_st_room) n s.(cbn_st_gam) s.(cbn_st_memo).
Definition ss_with_room (r : N) (s : cbn_state) : cbn_state :=
  cbn_mkState s.(cbn_st_heap) s.(cbn_st_next) r s.(cbn_st_steps) s.(cbn_st_gam) s.(cbn_st_memo).

(** ** The rows' inputs *)

(** S2: same code, [goff] 0, [nvals] 0, both environments empty. *)
Definition s2 : ss_in := ss_pair (CbnCSusp [] 0 0 (ss_code 0)) (CbnCSusp [] 0 0 (ss_code 0)).

(** S3: one environment of [k] distinct addresses, [nvals] [k], in both cells. *)
Definition s3 (k : nat) : ss_in :=
  let (vs, s) := ss_alloc_done k ss_s0 in
  ss_pair_on s (CbnCSusp vs k 0 (ss_code 0)) (CbnCSusp vs k 0 (ss_code 0)).

(** S4: one shared environment list; two separately built equal lists (the right one rebuilds
  every address). *)
Definition s4_env : list cbn_slot := [CbnSAddr ss_x0; CbnSAddr ss_x1; CbnSAddr ss_y].
Definition s4_shared : ss_in :=
  ss_pair (CbnCSusp s4_env 3 0 (ss_code 0)) (CbnCSusp s4_env 3 0 (ss_code 0)).
Definition s4_separate : ss_in :=
  ss_pair (CbnCSusp [CbnSAddr ss_x0; CbnSAddr ss_x1; CbnSAddr ss_y] 3 0 (ss_code 0))
    (CbnCSusp (map (fun a => CbnSAddr (CbnHAddr a.(cbn_ha_p))) [ss_x0; ss_x1; ss_y]) 3 0
       (ss_code 0)).

(** S5: an address differs at the first position; at the last position of 2 and of 300. The code
  reads the position that differs. *)
Definition s5_first : ss_in :=
  ss_pair (CbnCSusp [CbnSAddr ss_x0; CbnSAddr ss_y] 2 0 (ss_code 0))
    (CbnCSusp [CbnSAddr ss_x1; CbnSAddr ss_y] 2 0 (ss_code 0)).
Definition s5_last : ss_in :=
  ss_pair (CbnCSusp [CbnSAddr ss_y; CbnSAddr ss_x0] 2 0 (ss_code 1))
    (CbnCSusp [CbnSAddr ss_y; CbnSAddr ss_x1] 2 0 (ss_code 1)).
Definition s5_last_300 : ss_in :=
  ss_pair (CbnCSusp (ss_rep ss_y 299 ++ [CbnSAddr ss_x0]) 300 0 (ss_code 299))
    (CbnCSusp (ss_rep ss_y 299 ++ [CbnSAddr ss_x1]) 300 0 (ss_code 299)).

(** S6: an inline slot on the left, on the right, on both sides (different, and identical). The
  inline slot [ss_inl a] evaluates to the value of [a]. *)
Definition ss_inl (a : cbn_haddr) : cbn_slot := CbnSInl [CbnSAddr a] 1 0 (ss_code 0).
Definition s6_inl_left : ss_in :=
  ss_pair (CbnCSusp [ss_inl ss_x0] 1 0 (ss_code 0)) (CbnCSusp [CbnSAddr ss_x1] 1 0 (ss_code 0)).
Definition s6_inl_right : ss_in :=
  ss_pair (CbnCSusp [CbnSAddr ss_x1] 1 0 (ss_code 0)) (CbnCSusp [ss_inl ss_x0] 1 0 (ss_code 0)).
Definition s6_inl_both : ss_in :=
  ss_pair (CbnCSusp [ss_inl ss_x0] 1 0 (ss_code 0)) (CbnCSusp [ss_inl ss_x1] 1 0 (ss_code 0)).
Definition s6_inl_identical : ss_in :=
  ss_pair (CbnCSusp [ss_inl ss_x0] 1 0 (ss_code 0)) (CbnCSusp [ss_inl ss_x0] 1 0 (ss_code 0)).

(** S7: lengths differ, equal [nvals] (outside the machine invariant): left shorter, right
  shorter, left empty, right empty. The shorter list is a prefix of the longer one. The code reads
  past the shorter list, into the context. *)
Definition s7_left_shorter : ss_in :=
  ss_pair (CbnCSusp [CbnSAddr ss_x0] 1 0 (ss_code 1))
    (CbnCSusp [CbnSAddr ss_x0; CbnSAddr ss_x1] 1 0 (ss_code 1)).
Definition s7_right_shorter : ss_in :=
  ss_pair (CbnCSusp [CbnSAddr ss_x0; CbnSAddr ss_x1] 1 0 (ss_code 1))
    (CbnCSusp [CbnSAddr ss_x0] 1 0 (ss_code 1)).
Definition s7_left_empty : ss_in :=
  ss_pair (CbnCSusp [] 0 0 (ss_code 0)) (CbnCSusp [CbnSAddr ss_x0] 0 0 (ss_code 0)).
Definition s7_right_empty : ss_in :=
  ss_pair (CbnCSusp [CbnSAddr ss_x0] 0 0 (ss_code 0)) (CbnCSusp [] 0 0 (ss_code 0)).

(** S8: [goff] alone differs; [nvals] alone differs (outside the machine invariant). The code reads
  the context, at a variable that the differing field moves. *)
Definition s8_goff : ss_in :=
  ss_pair (CbnCSusp [CbnSAddr ss_x0] 1 0 (ss_code 1)) (CbnCSusp [CbnSAddr ss_x0] 1 1 (ss_code 1)).
Definition s8_nvals : ss_in :=
  ss_pair (CbnCSusp [CbnSAddr ss_x0] 1 0 (ss_code 2)) (CbnCSusp [CbnSAddr ss_x0] 2 0 (ss_code 2)).

(** S9: the entry differs; the path differs; each also with equal terms. *)
Definition s9_env : list cbn_slot := [CbnSAddr ss_x0; CbnSAddr ss_x1].
Definition s9_entry : ss_in :=
  ss_pair (CbnCSusp s9_env 2 0 (ss_code 0))
    (CbnCSusp s9_env 2 0 (cbn_mkCode (cbn_key_of_succ_nat 7) cbn_path_nil (tRel 1))).
Definition s9_path : ss_in :=
  ss_pair (CbnCSusp s9_env 2 0 (ss_code 0))
    (CbnCSusp s9_env 2 0
       (cbn_mkCode (cbn_key_of_succ_nat 0) (cbn_path_push 1%N cbn_path_nil) (tRel 1))).
Definition s9_entry_equal_terms : ss_in :=
  ss_pair (CbnCSusp s9_env 2 0 (ss_code 0))
    (CbnCSusp s9_env 2 0 (cbn_mkCode (cbn_key_of_succ_nat 7) cbn_path_nil (tRel 0))).
Definition s9_path_equal_terms : ss_in :=
  ss_pair (CbnCSusp s9_env 2 0 (ss_code 0))
    (CbnCSusp s9_env 2 0
       (cbn_mkCode (cbn_key_of_succ_nat 0) (cbn_path_push 1%N cbn_path_nil) (tRel 0))).

(** S10: equal lists, equal [nvals] 3 that differ from the list length 1. *)
Definition s10 : ss_in :=
  ss_pair (CbnCSusp [CbnSAddr ss_x0] 3 0 (ss_code 0)) (CbnCSusp [CbnSAddr ss_x0] 3 0 (ss_code 0)).

(** S11: one cell of each kind on [ss_s0]. The suspension forces to level 10; the done cells are
  [ss_x1] (level 11), [ss_y] (level 12) and [s11_done] (level 11 again); two busy cells, two
  forwarded cells, and the two addresses after the last one allocated, which are missing. *)
Definition s11_st_susp := cbn_alloc_now (CbnCSusp [CbnSAddr ss_x0] 1 0 (ss_code 0)) ss_s0.
Definition s11_susp : cbn_haddr := fst s11_st_susp.
Definition s11_st_done := cbn_alloc_now (ss_v 11) (snd s11_st_susp).
Definition s11_done : cbn_haddr := fst s11_st_done.
Definition s11_st_busy1 := cbn_alloc_now CbnCBusy (snd s11_st_done).
Definition s11_busy1 : cbn_haddr := fst s11_st_busy1.
Definition s11_st_busy2 := cbn_alloc_now CbnCBusy (snd s11_st_busy1).
Definition s11_busy2 : cbn_haddr := fst s11_st_busy2.
Definition s11_st_fwd1 := cbn_alloc_now (CbnCFwd ss_x0) (snd s11_st_busy2).
Definition s11_fwd1 : cbn_haddr := fst s11_st_fwd1.
Definition s11_st_fwd2 := cbn_alloc_now (CbnCFwd ss_x1) (snd s11_st_fwd1).
Definition s11_fwd2 : cbn_haddr := fst s11_st_fwd2.
Definition s11_s : cbn_state := snd s11_st_fwd2.
Definition s11_miss1 : cbn_haddr := CbnHAddr s11_s.(cbn_st_next).
Definition s11_miss2 : cbn_haddr := CbnHAddr (Pos.succ s11_s.(cbn_st_next)).
Definition s11 (a1 a2 : cbn_haddr) : ss_in := (a1, a2, s11_s).

(** S13, S14 and S15: a pair on which the guard is true, environment [[ss_x0]]. S13 sets the steps
  left, S14 the collector's room. *)
Definition s13_base : ss_in :=
  ss_pair (CbnCSusp [CbnSAddr ss_x0] 1 0 (ss_code 0)) (CbnCSusp [CbnSAddr ss_x0] 1 0 (ss_code 0)).
Definition s13 (n : N) : ss_in :=
  (ss_a1 s13_base, ss_a2 s13_base, ss_with_steps n (ss_st s13_base)).
Definition s14 : ss_in := (ss_a1 s13_base, ss_a2 s13_base, ss_with_room 0%N (ss_st s13_base)).
Definition s15 : ss_in :=
  ss_pair (CbnCSusp [CbnSAddr ss_x0; CbnSAddr ss_x1] 2 0 (ss_code 0))
    (CbnCSusp [CbnSAddr ss_x0; CbnSAddr ss_x1] 2 0 (ss_code 0)).

(** S16: the S13 pair before [cbn_collect] renames it. *)
Definition s16_pre : ss_in := s13_base.

(** S17: a guard-true pair on the S11 state (so its busy cells are there), and two missing
  addresses after it. *)
Definition s17 : ss_in :=
  ss_pair_on s11_s (CbnCSusp [CbnSAddr ss_x0] 1 0 (ss_code 0))
    (CbnCSusp [CbnSAddr ss_x0] 1 0 (ss_code 0)).
Definition s17_miss1 : cbn_haddr := CbnHAddr (ss_st s17).(cbn_st_next).
Definition s17_miss2 : cbn_haddr := CbnHAddr (Pos.succ (ss_st s17).(cbn_st_next)).

(** ** S18: the guard's text, copied, and seven mutants of the copy

  [ss_walk] and [ss_copy] are the text of [cbn_slots_same_addrs] and [cbn_susp_same];
  [s18_copy_is_guard] (Part B) proves [ss_copy] equal to [cbn_susp_same]. Each mutant drops one
  test. The guard has no length test apart from its walk, so there is no separate length mutant:
  the walk's end (M3) is that test. *)
Fixpoint ss_walk (l1 l2 : list cbn_slot) : bool :=
  match l1, l2 with
  | [], [] => true
  | CbnSAddr a1 :: l1, CbnSAddr a2 :: l2 => cbn_haddr_eqb a1 a2 && ss_walk l1 l2
  | _, _ => false
  end.

Definition ss_copy (a1 a2 : cbn_haddr) (s : cbn_state) : bool :=
  match cbn_heap_get a1 s with
  | Some (CbnCSusp vs1 n1 o1 c1) =>
    match cbn_heap_get a2 s with
    | Some (CbnCSusp vs2 n2 o2 c2) =>
      Nat.eqb n1 n2 && Nat.eqb o1 o2 && cbn_same_id c1 c2 && ss_walk vs1 vs2
    | _ => false
    end
  | _ => false
  end.

(** M1: address equality dropped. *)
Fixpoint ss_m1_walk (l1 l2 : list cbn_slot) : bool :=
  match l1, l2 with
  | [], [] => true
  | CbnSAddr _ :: l1, CbnSAddr _ :: l2 => ss_m1_walk l1 l2
  | _, _ => false
  end.

Definition ss_m1 (a1 a2 : cbn_haddr) (s : cbn_state) : bool :=
  match cbn_heap_get a1 s with
  | Some (CbnCSusp vs1 n1 o1 c1) =>
    match cbn_heap_get a2 s with
    | Some (CbnCSusp vs2 n2 o2 c2) =>
      Nat.eqb n1 n2 && Nat.eqb o1 o2 && cbn_same_id c1 c2 && ss_m1_walk vs1 vs2
    | _ => false
    end
  | _ => false
  end.

(** M2: inline-slot rejection dropped (any other pair of slots is skipped). *)
Fixpoint ss_m2_walk (l1 l2 : list cbn_slot) : bool :=
  match l1, l2 with
  | [], [] => true
  | CbnSAddr a1 :: l1, CbnSAddr a2 :: l2 => cbn_haddr_eqb a1 a2 && ss_m2_walk l1 l2
  | _ :: l1, _ :: l2 => ss_m2_walk l1 l2
  | _, _ => false
  end.

Definition ss_m2 (a1 a2 : cbn_haddr) (s : cbn_state) : bool :=
  match cbn_heap_get a1 s with
  | Some (CbnCSusp vs1 n1 o1 c1) =>
    match cbn_heap_get a2 s with
    | Some (CbnCSusp vs2 n2 o2 c2) =>
      Nat.eqb n1 n2 && Nat.eqb o1 o2 && cbn_same_id c1 c2 && ss_m2_walk vs1 vs2
    | _ => false
    end
  | _ => false
  end.

(** M3: the walk's end dropped (a prefix is accepted). *)
Fixpoint ss_m3_walk (l1 l2 : list cbn_slot) : bool :=
  match l1, l2 with
  | [], _ | _, [] => true
  | CbnSAddr a1 :: l1, CbnSAddr a2 :: l2 => cbn_haddr_eqb a1 a2 && ss_m3_walk l1 l2
  | _, _ => false
  end.

Definition ss_m3 (a1 a2 : cbn_haddr) (s : cbn_state) : bool :=
  match cbn_heap_get a1 s with
  | Some (CbnCSusp vs1 n1 o1 c1) =>
    match cbn_heap_get a2 s with
    | Some (CbnCSusp vs2 n2 o2 c2) =>
      Nat.eqb n1 n2 && Nat.eqb o1 o2 && cbn_same_id c1 c2 && ss_m3_walk vs1 vs2
    | _ => false
    end
  | _ => false
  end.

(** M4: [nvals] dropped. *)
Definition ss_m4 (a1 a2 : cbn_haddr) (s : cbn_state) : bool :=
  match cbn_heap_get a1 s with
  | Some (CbnCSusp vs1 _ o1 c1) =>
    match cbn_heap_get a2 s with
    | Some (CbnCSusp vs2 _ o2 c2) =>
      Nat.eqb o1 o2 && cbn_same_id c1 c2 && ss_walk vs1 vs2
    | _ => false
    end
  | _ => false
  end.

(** M5: [goff] dropped. *)
Definition ss_m5 (a1 a2 : cbn_haddr) (s : cbn_state) : bool :=
  match cbn_heap_get a1 s with
  | Some (CbnCSusp vs1 n1 _ c1) =>
    match cbn_heap_get a2 s with
    | Some (CbnCSusp vs2 n2 _ c2) =>
      Nat.eqb n1 n2 && cbn_same_id c1 c2 && ss_walk vs1 vs2
    | _ => false
    end
  | _ => false
  end.

(** M6: same ID dropped. *)
Definition ss_m6 (a1 a2 : cbn_haddr) (s : cbn_state) : bool :=
  match cbn_heap_get a1 s with
  | Some (CbnCSusp vs1 n1 o1 _) =>
    match cbn_heap_get a2 s with
    | Some (CbnCSusp vs2 n2 o2 _) =>
      Nat.eqb n1 n2 && Nat.eqb o1 o2 && ss_walk vs1 vs2
    | _ => false
    end
  | _ => false
  end.

(** M7: both suspensions dropped (true when the second cell is not a suspension). *)
Definition ss_m7 (a1 a2 : cbn_haddr) (s : cbn_state) : bool :=
  match cbn_heap_get a1 s with
  | Some (CbnCSusp vs1 n1 o1 c1) =>
    match cbn_heap_get a2 s with
    | Some (CbnCSusp vs2 n2 o2 c2) =>
      Nat.eqb n1 n2 && Nat.eqb o1 o2 && cbn_same_id c1 c2 && ss_walk vs1 vs2
    | _ => true
    end
  | _ => false
  end.

Definition ss_on (g : cbn_haddr -> cbn_haddr -> cbn_state -> bool) (p : ss_in) : bool :=
  g (ss_a1 p) (ss_a2 p) (ss_st p).

(** Whether [a] holds a suspension in [s]; whether a result is not [CbnCOk (_, _, s)] for any [s]
  in which [a] still holds a suspension. *)
Definition ss_susp_at (a : cbn_haddr) (s : cbn_state) : bool :=
  match cbn_heap_get a s with Some (CbnCSusp _ _ _ _) => true | _ => false end.

Definition ss_not_kept (r : cbn_res (bool * list cbn_root * cbn_state)) (a : cbn_haddr) : bool :=
  match r with
  | CbnCOk (_, _, s) => negb (ss_susp_at a s)
  | CbnCFail _ => true
  end.

Section SameSusp.
  Context {cf : checker_flags} (X_type : abstract_env_impl) (X : X_type.π2.π1).

  (** The arm, and the call F's arm makes, on an input. *)
  Definition ss_slot (le : conv_pb) (p : ss_in) : cbn_res (bool * list cbn_root * cbn_state) :=
    cbn_conv_slot X_type X ss_Γ ss_nctx cbn_depth ss_lvl le (CbnSAddr (ss_a1 p))
      (CbnSAddr (ss_a2 p)) ss_rs (ss_st p).

  Definition ss_eval (le : conv_pb) (p : ss_in) : cbn_res (bool * list cbn_root * cbn_state) :=
    cbn_conv_eval X_type X ss_Γ ss_nctx cbn_depth ss_lvl le (CbnSAddr (ss_a1 p))
      (CbnSAddr (ss_a2 p)) ss_rs (ss_st p).

  (** ** S1: [a1 = a2]: F's alias answer. The alias arm comes before the guard: on a busy cell
    and on a missing address, evaluating would fail, and the arm still answers [true]. *)

  (* S1 *)
  Lemma s1_alias_susp :
    ss_slot Conv (s11 s11_susp s11_susp) = CbnCOk (true, ss_rs, s11_s).
  Proof. vm_compute. reflexivity. Qed.

  (* S1 *)
  Lemma s1_alias_busy :
    ss_slot Conv (s11 s11_busy1 s11_busy1) = CbnCOk (true, ss_rs, s11_s)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_busy1 s11_busy1)) = SsFail CbnWBusy.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S1 *)
  Lemma s1_alias_missing :
    ss_slot Conv (s11 s11_miss1 s11_miss1) = CbnCOk (true, ss_rs, s11_s)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_miss1 s11_miss1)) = SsFail CbnWDangling.
  Proof. vm_compute. split; reflexivity. Qed.

  (** ** S5: an address differs: fallback *)

  (* S5 *)
  Lemma s5_first_differs :
    ss_slot Conv s5_first = ss_eval Conv s5_first
    /\ ss_outcome_of (ss_eval Conv s5_first) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S5 *)
  Lemma s5_last_differs :
    ss_slot Conv s5_last = ss_eval Conv s5_last /\ ss_outcome_of (ss_eval Conv s5_last) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S5 *)
  Lemma s5_last_of_300_differs :
    ss_slot Conv s5_last_300 = ss_eval Conv s5_last_300
    /\ ss_outcome_of (ss_eval Conv s5_last_300) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (** ** S6: an inline slot: fallback *)

  (* S6 *)
  Lemma s6_inline_left :
    ss_slot Conv s6_inl_left = ss_eval Conv s6_inl_left
    /\ ss_outcome_of (ss_eval Conv s6_inl_left) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S6 *)
  Lemma s6_inline_right :
    ss_slot Conv s6_inl_right = ss_eval Conv s6_inl_right
    /\ ss_outcome_of (ss_eval Conv s6_inl_right) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S6 *)
  Lemma s6_inline_both :
    ss_slot Conv s6_inl_both = ss_eval Conv s6_inl_both
    /\ ss_outcome_of (ss_eval Conv s6_inl_both) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S6: identical inline slots: the guard rejects them too; F's comparison answers true. *)
  Lemma s6_inline_identical :
    ss_slot Conv s6_inl_identical = ss_eval Conv s6_inl_identical
    /\ ss_outcome_of (ss_eval Conv s6_inl_identical) = SsTrue.
  Proof. vm_compute. split; reflexivity. Qed.

  (** ** S7: lengths differ: fallback *)

  (* S7 *)
  Lemma s7_left_shorter_falls_back :
    ss_slot Conv s7_left_shorter = ss_eval Conv s7_left_shorter
    /\ ss_outcome_of (ss_eval Conv s7_left_shorter) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S7 *)
  Lemma s7_right_shorter_falls_back :
    ss_slot Conv s7_right_shorter = ss_eval Conv s7_right_shorter
    /\ ss_outcome_of (ss_eval Conv s7_right_shorter) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S7 *)
  Lemma s7_left_empty_falls_back :
    ss_slot Conv s7_left_empty = ss_eval Conv s7_left_empty
    /\ ss_outcome_of (ss_eval Conv s7_left_empty) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S7 *)
  Lemma s7_right_empty_falls_back :
    ss_slot Conv s7_right_empty = ss_eval Conv s7_right_empty
    /\ ss_outcome_of (ss_eval Conv s7_right_empty) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (** ** S8: [goff] or [nvals] differs: fallback *)

  (* S8 *)
  Lemma s8_goff_falls_back :
    ss_slot Conv s8_goff = ss_eval Conv s8_goff /\ ss_outcome_of (ss_eval Conv s8_goff) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S8 *)
  Lemma s8_nvals_falls_back :
    ss_slot Conv s8_nvals = ss_eval Conv s8_nvals
    /\ ss_outcome_of (ss_eval Conv s8_nvals) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (** ** S9: different code IDs: fallback. With equal terms F's comparison answers true; the
    arm's result is still [cbn_conv_eval]'s (forced cells), so the guard compared no terms. *)

  (* S9 *)
  Lemma s9_entry_falls_back :
    ss_slot Conv s9_entry = ss_eval Conv s9_entry
    /\ ss_outcome_of (ss_eval Conv s9_entry) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S9 *)
  Lemma s9_path_falls_back :
    ss_slot Conv s9_path = ss_eval Conv s9_path /\ ss_outcome_of (ss_eval Conv s9_path) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S9 *)
  Lemma s9_entry_equal_terms_falls_back :
    ss_slot Conv s9_entry_equal_terms = ss_eval Conv s9_entry_equal_terms
    /\ ss_outcome_of (ss_eval Conv s9_entry_equal_terms) = SsTrue.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S9 *)
  Lemma s9_path_equal_terms_falls_back :
    ss_slot Conv s9_path_equal_terms = ss_eval Conv s9_path_equal_terms
    /\ ss_outcome_of (ss_eval Conv s9_path_equal_terms) = SsTrue.
  Proof. vm_compute. split; reflexivity. Qed.

  (** ** S11: the 24 ordered cell-kind pairs other than suspension/suspension: F's result *)

  (* S11 *)
  Lemma s11_susp_done :
    ss_slot Conv (s11 s11_susp ss_x1) = ss_eval Conv (s11 s11_susp ss_x1)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_susp ss_x1)) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_susp_busy :
    ss_slot Conv (s11 s11_susp s11_busy1) = ss_eval Conv (s11 s11_susp s11_busy1)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_susp s11_busy1)) = SsFail CbnWBusy.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_susp_fwd :
    ss_slot Conv (s11 s11_susp s11_fwd1) = ss_eval Conv (s11 s11_susp s11_fwd1)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_susp s11_fwd1)) = SsFail CbnWDangling.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_susp_missing :
    ss_slot Conv (s11 s11_susp s11_miss1) = ss_eval Conv (s11 s11_susp s11_miss1)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_susp s11_miss1)) = SsFail CbnWDangling.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_done_susp :
    ss_slot Conv (s11 ss_x1 s11_susp) = ss_eval Conv (s11 ss_x1 s11_susp)
    /\ ss_outcome_of (ss_eval Conv (s11 ss_x1 s11_susp)) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11: done/done, different values. *)
  Lemma s11_done_done :
    ss_slot Conv (s11 ss_x1 ss_y) = ss_eval Conv (s11 ss_x1 ss_y)
    /\ ss_outcome_of (ss_eval Conv (s11 ss_x1 ss_y)) = SsFalse.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11: done/done, equal values in two cells. *)
  Lemma s11_done_done_equal_values :
    ss_slot Conv (s11 ss_x1 s11_done) = ss_eval Conv (s11 ss_x1 s11_done)
    /\ ss_outcome_of (ss_eval Conv (s11 ss_x1 s11_done)) = SsTrue.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_done_busy :
    ss_slot Conv (s11 ss_x1 s11_busy1) = ss_eval Conv (s11 ss_x1 s11_busy1)
    /\ ss_outcome_of (ss_eval Conv (s11 ss_x1 s11_busy1)) = SsFail CbnWBusy.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_done_fwd :
    ss_slot Conv (s11 ss_x1 s11_fwd1) = ss_eval Conv (s11 ss_x1 s11_fwd1)
    /\ ss_outcome_of (ss_eval Conv (s11 ss_x1 s11_fwd1)) = SsFail CbnWDangling.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_done_missing :
    ss_slot Conv (s11 ss_x1 s11_miss1) = ss_eval Conv (s11 ss_x1 s11_miss1)
    /\ ss_outcome_of (ss_eval Conv (s11 ss_x1 s11_miss1)) = SsFail CbnWDangling.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_busy_susp :
    ss_slot Conv (s11 s11_busy1 s11_susp) = ss_eval Conv (s11 s11_busy1 s11_susp)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_busy1 s11_susp)) = SsFail CbnWBusy.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_busy_done :
    ss_slot Conv (s11 s11_busy1 ss_x1) = ss_eval Conv (s11 s11_busy1 ss_x1)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_busy1 ss_x1)) = SsFail CbnWBusy.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_busy_busy :
    ss_slot Conv (s11 s11_busy1 s11_busy2) = ss_eval Conv (s11 s11_busy1 s11_busy2)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_busy1 s11_busy2)) = SsFail CbnWBusy.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_busy_fwd :
    ss_slot Conv (s11 s11_busy1 s11_fwd1) = ss_eval Conv (s11 s11_busy1 s11_fwd1)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_busy1 s11_fwd1)) = SsFail CbnWBusy.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_busy_missing :
    ss_slot Conv (s11 s11_busy1 s11_miss1) = ss_eval Conv (s11 s11_busy1 s11_miss1)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_busy1 s11_miss1)) = SsFail CbnWBusy.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_fwd_susp :
    ss_slot Conv (s11 s11_fwd1 s11_susp) = ss_eval Conv (s11 s11_fwd1 s11_susp)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_fwd1 s11_susp)) = SsFail CbnWDangling.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_fwd_done :
    ss_slot Conv (s11 s11_fwd1 ss_x1) = ss_eval Conv (s11 s11_fwd1 ss_x1)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_fwd1 ss_x1)) = SsFail CbnWDangling.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_fwd_busy :
    ss_slot Conv (s11 s11_fwd1 s11_busy1) = ss_eval Conv (s11 s11_fwd1 s11_busy1)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_fwd1 s11_busy1)) = SsFail CbnWDangling.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_fwd_fwd :
    ss_slot Conv (s11 s11_fwd1 s11_fwd2) = ss_eval Conv (s11 s11_fwd1 s11_fwd2)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_fwd1 s11_fwd2)) = SsFail CbnWDangling.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_fwd_missing :
    ss_slot Conv (s11 s11_fwd1 s11_miss1) = ss_eval Conv (s11 s11_fwd1 s11_miss1)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_fwd1 s11_miss1)) = SsFail CbnWDangling.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_missing_susp :
    ss_slot Conv (s11 s11_miss1 s11_susp) = ss_eval Conv (s11 s11_miss1 s11_susp)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_miss1 s11_susp)) = SsFail CbnWDangling.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_missing_done :
    ss_slot Conv (s11 s11_miss1 ss_x1) = ss_eval Conv (s11 s11_miss1 ss_x1)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_miss1 ss_x1)) = SsFail CbnWDangling.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_missing_busy :
    ss_slot Conv (s11 s11_miss1 s11_busy1) = ss_eval Conv (s11 s11_miss1 s11_busy1)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_miss1 s11_busy1)) = SsFail CbnWDangling.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_missing_fwd :
    ss_slot Conv (s11 s11_miss1 s11_fwd1) = ss_eval Conv (s11 s11_miss1 s11_fwd1)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_miss1 s11_fwd1)) = SsFail CbnWDangling.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S11 *)
  Lemma s11_missing_missing :
    ss_slot Conv (s11 s11_miss1 s11_miss2) = ss_eval Conv (s11 s11_miss1 s11_miss2)
    /\ ss_outcome_of (ss_eval Conv (s11 s11_miss1 s11_miss2)) = SsFail CbnWDangling.
  Proof. vm_compute. split; reflexivity. Qed.

  (** ** S12: no depth fuel: [CbnWDepth], as at F (on the S2 pair, where the guard is true) *)

  (* S12 *)
  Lemma s12_no_fuel :
    cbn_conv_slot X_type X ss_Γ ss_nctx CbnFO ss_lvl Conv (CbnSAddr (ss_a1 s2))
      (CbnSAddr (ss_a2 s2)) ss_rs (ss_st s2) = CbnCFail CbnWDepth.
  Proof. reflexivity. Qed.

  (* S12: F's call with the fuel left after the arm's unit, [CbnFO]. *)
  Lemma s12_eval_no_fuel :
    cbn_conv_eval X_type X ss_Γ ss_nctx CbnFO ss_lvl Conv (CbnSAddr (ss_a1 s2))
      (CbnSAddr (ss_a2 s2)) ss_rs (ss_st s2) = CbnCFail CbnWDepth.
  Proof. reflexivity. Qed.

  (** ** S13: F's call runs out of steps with 0, 1 and 2 steps left *)

  (* S13 *)
  Lemma s13_eval_steps_0 : ss_eval Conv (s13 0%N) = CbnCFail CbnWSteps.
  Proof. vm_compute. reflexivity. Qed.

  (* S13 *)
  Lemma s13_eval_steps_1 : ss_eval Conv (s13 1%N) = CbnCFail CbnWSteps.
  Proof. vm_compute. reflexivity. Qed.

  (* S13 *)
  Lemma s13_eval_steps_2 : ss_eval Conv (s13 2%N) = CbnCFail CbnWSteps.
  Proof. vm_compute. reflexivity. Qed.

  (** ** S14: the collector is due in the S14 state *)

  (* S14 *)
  Lemma s14_gc_due : cbn_gc_due (ss_st s14) = true.
  Proof. vm_compute. reflexivity. Qed.

  (** ** S17: the pairs that S17 puts at skipped positions fail when compared *)

  (* S17 *)
  Lemma s17_skipped_pairs_would_fail :
    ss_outcome_of (ss_eval Conv (s11_busy1, s11_busy2, ss_st s17)) = SsFail CbnWBusy
    /\ ss_outcome_of (ss_eval Conv (s17_miss1, s17_miss2, ss_st s17)) = SsFail CbnWDangling.
  Proof. vm_compute. split; reflexivity. Qed.

  (** ** The true rows are false at F: on each true row's input (Part B), the first cell is a
    suspension, and F's call either fails or returns a state in which it no longer is (it was
    forced). So F's arm does not answer [CbnCOk (true, ss_rs, s)] with the input state there.
    (S12's one-unit row: [s12_eval_no_fuel]. S16 renames the S13 pair.) *)

  (* S2, S3, S4, S10, S13, S14, S15, S17 *)
  Lemma ss_true_rows_red_at_F :
    forallb (fun p => ss_susp_at (ss_a1 p) (ss_st p) && ss_not_kept (ss_eval Conv p) (ss_a1 p))
      [s2; s3 1; s3 255; s3 256; s3 257; s3 300; s4_shared; s4_separate; s10; s13 0%N; s13 1%N;
       s13 2%N; s14; s15; s17] = true
    /\ ss_susp_at (ss_a1 s15) (ss_st s15) && ss_not_kept (ss_eval Cumul s15) (ss_a1 s15) = true.
  Proof. vm_compute. split; reflexivity. Qed.

  (** * Part B: the rule. At F, this file stops at the next definition. *)

  Definition ss_guard (p : ss_in) : bool := ss_on cbn_susp_same p.

  (* S18: the mutants' text is the guard's. *)
  Lemma s18_copy_is_guard : forall a1 a2 s, ss_copy a1 a2 s = cbn_susp_same a1 a2 s.
  Proof. intros a1 a2 s. reflexivity. Qed.

  (** ** S2: empty environments: true, nothing forced *)

  (* S2 *)
  Lemma s2_empty_envs_true : ss_slot Conv s2 = CbnCOk (true, ss_rs, ss_st s2).
  Proof. vm_compute. reflexivity. Qed.

  (* S2: both cells are still suspensions afterwards, and no step was spent from [cbn_init]'s
     count. *)
  Lemma s2_cells_stay_suspended :
    match ss_slot Conv s2 with
    | CbnCOk (_, _, s) =>
      cbn_heap_get (ss_a1 s2) s = Some (CbnCSusp [] 0 0 (ss_code 0))
      /\ cbn_heap_get (ss_a2 s2) s = Some (CbnCSusp [] 0 0 (ss_code 0))
      /\ s.(cbn_st_steps) = cbn_steps
    | CbnCFail _ => False
    end.
  Proof. vm_compute. repeat split; reflexivity. Qed.

  (** ** S3: environments of 1, 255, 256, 257 and 300 equal addresses: true *)

  (* S3 *)
  Lemma s3_env_1 : ss_slot Conv (s3 1) = CbnCOk (true, ss_rs, ss_st (s3 1)).
  Proof. vm_compute. reflexivity. Qed.

  (* S3 *)
  Lemma s3_env_255 : ss_slot Conv (s3 255) = CbnCOk (true, ss_rs, ss_st (s3 255)).
  Proof. vm_compute. reflexivity. Qed.

  (* S3 *)
  Lemma s3_env_256 : ss_slot Conv (s3 256) = CbnCOk (true, ss_rs, ss_st (s3 256)).
  Proof. vm_compute. reflexivity. Qed.

  (* S3 *)
  Lemma s3_env_257 : ss_slot Conv (s3 257) = CbnCOk (true, ss_rs, ss_st (s3 257)).
  Proof. vm_compute. reflexivity. Qed.

  (* S3 *)
  Lemma s3_env_300 : ss_slot Conv (s3 300) = CbnCOk (true, ss_rs, ss_st (s3 300)).
  Proof. vm_compute. reflexivity. Qed.

  (** ** S4: one shared list; two separately built equal lists: true *)

  (* S4 *)
  Lemma s4_shared_list_true : ss_slot Conv s4_shared = CbnCOk (true, ss_rs, ss_st s4_shared).
  Proof. vm_compute. reflexivity. Qed.

  (* S4 *)
  Lemma s4_separate_lists_true : ss_slot Conv s4_separate = CbnCOk (true, ss_rs, ss_st s4_separate).
  Proof. vm_compute. reflexivity. Qed.

  (** ** S10: equal lists, equal [nvals] that differ from the list length: true (outside the
    machine invariant; the soundness claim covers only invariant states) *)

  (* S10 *)
  Lemma s10_nvals_not_length_true : ss_slot Conv s10 = CbnCOk (true, ss_rs, ss_st s10).
  Proof. vm_compute. reflexivity. Qed.

  (** ** S12: the guard needs no fuel beyond the arm's unit, where F's call has none *)

  (* S12 *)
  Lemma s12_one_unit_true :
    cbn_conv_slot X_type X ss_Γ ss_nctx (CbnFS (fun _ => CbnFO)) ss_lvl Conv (CbnSAddr (ss_a1 s2))
      (CbnSAddr (ss_a2 s2)) ss_rs (ss_st s2) = CbnCOk (true, ss_rs, ss_st s2).
  Proof. vm_compute. reflexivity. Qed.

  (** ** S13: true with 0, 1 and 2 steps left *)

  (* S13 *)
  Lemma s13_steps_0_true : ss_slot Conv (s13 0%N) = CbnCOk (true, ss_rs, ss_st (s13 0%N)).
  Proof. vm_compute. reflexivity. Qed.

  (* S13 *)
  Lemma s13_steps_1_true : ss_slot Conv (s13 1%N) = CbnCOk (true, ss_rs, ss_st (s13 1%N)).
  Proof. vm_compute. reflexivity. Qed.

  (* S13 *)
  Lemma s13_steps_2_true : ss_slot Conv (s13 2%N) = CbnCOk (true, ss_rs, ss_st (s13 2%N)).
  Proof. vm_compute. reflexivity. Qed.

  (** ** S14: true with the collector due ([s14_gc_due]); no collection runs *)

  (* S14 *)
  Lemma s14_gc_due_true : ss_slot Conv s14 = CbnCOk (true, ss_rs, ss_st s14).
  Proof. vm_compute. reflexivity. Qed.

  (** ** S15: true at [Conv] and at [Cumul] *)

  (* S15 *)
  Lemma s15_conv_true : ss_slot Conv s15 = CbnCOk (true, ss_rs, ss_st s15).
  Proof. vm_compute. reflexivity. Qed.

  (* S15 *)
  Lemma s15_cumul_true : ss_slot Cumul s15 = CbnCOk (true, ss_rs, ss_st s15).
  Proof. vm_compute. reflexivity. Qed.

  (** ** S16: the same pair after [cbn_collect] renamed its addresses: true. The new addresses are
    the returned roots; they differ from the old ones and from each other. *)

  (* S16 *)
  Lemma s16_renamed_pair_true :
    match cbn_collect [CbnRA (ss_a1 s16_pre); CbnRA (ss_a2 s16_pre)] (ss_st s16_pre) with
    | CbnCOk (([CbnRA b1; CbnRA b2] as rs), s) =>
      (cbn_haddr_eqb b1 (ss_a1 s16_pre) || cbn_haddr_eqb b2 (ss_a2 s16_pre) || cbn_haddr_eqb b1 b2)
        = false
      /\ cbn_conv_slot X_type X ss_Γ ss_nctx cbn_depth ss_lvl Conv (CbnSAddr b1) (CbnSAddr b2) rs s
         = CbnCOk (true, rs, s)
    | _ => False
    end.
  Proof. vm_compute. split; reflexivity. Qed.

  (** ** S17: the arm reached through [cbn_conv_cells] and through [cbn_same_code_cells] *)

  (* S17: spines [[a1; x0]] and [[a2; x0]]. *)
  Lemma s17_through_conv_cells :
    cbn_conv_cells X_type X ss_Γ ss_nctx cbn_depth ss_lvl [ss_a1 s17; ss_x0] [ss_a2 s17; ss_x0]
      ss_rs (ss_st s17) = CbnCOk (true, ss_rs, ss_st s17).
  Proof. vm_compute. reflexivity. Qed.

  (* S17: code [tRel 1] over three slots. Positions 0 and 2 do not occur in it, so
     [noccur_between] skips them: their pairs (two busy cells; two missing addresses) fail when
     compared ([s17_skipped_pairs_would_fail]), and the call still answers true. Position 1 is the
     guard-true pair. *)
  Lemma s17_through_same_code_cells :
    cbn_same_code_cells X_type X ss_Γ ss_nctx cbn_depth ss_lvl (tRel 1) 0
      [CbnSAddr s11_busy1; CbnSAddr (ss_a1 s17); CbnSAddr s17_miss1]
      [CbnSAddr s11_busy2; CbnSAddr (ss_a2 s17); CbnSAddr s17_miss2] ss_rs (ss_st s17)
    = CbnCOk (true, ss_rs, ss_st s17).
  Proof. vm_compute. reflexivity. Qed.

  (** ** S18: each mutant answers true on a fallback input whose expected result is not true, where
    the guard answers false. None of the seven answers like the guard on every row, so none is
    listed as equivalent. *)

  (* S18, M1 (address equality): S5, [s5_first_differs] (SsFalse). *)
  Lemma s18_m1_address_caught_by_s5 : ss_on ss_m1 s5_first = true /\ ss_guard s5_first = false.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S18, M2 (inline-slot rejection): S6, [s6_inline_left] (SsFalse). *)
  Lemma s18_m2_inline_caught_by_s6 : ss_on ss_m2 s6_inl_left = true /\ ss_guard s6_inl_left = false.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S18, M3 (the walk's end, a prefix accepted): S7, [s7_left_shorter_falls_back] (SsFalse). *)
  Lemma s18_m3_prefix_caught_by_s7 :
    ss_on ss_m3 s7_left_shorter = true /\ ss_guard s7_left_shorter = false.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S18, M4 ([nvals]): S8, [s8_nvals_falls_back] (SsFalse). *)
  Lemma s18_m4_nvals_caught_by_s8 : ss_on ss_m4 s8_nvals = true /\ ss_guard s8_nvals = false.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S18, M5 ([goff]): S8, [s8_goff_falls_back] (SsFalse). *)
  Lemma s18_m5_goff_caught_by_s8 : ss_on ss_m5 s8_goff = true /\ ss_guard s8_goff = false.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S18, M6 (same ID): S9, [s9_entry_falls_back] (SsFalse). *)
  Lemma s18_m6_same_id_caught_by_s9 : ss_on ss_m6 s9_entry = true /\ ss_guard s9_entry = false.
  Proof. vm_compute. split; reflexivity. Qed.

  (* S18, M7 (both suspensions): S11, [s11_susp_done] (SsFalse). *)
  Lemma s18_m7_both_susp_caught_by_s11 :
    ss_on ss_m7 (s11 s11_susp ss_x1) = true /\ ss_guard (s11 s11_susp ss_x1) = false.
  Proof. vm_compute. split; reflexivity. Qed.
End SameSusp.
