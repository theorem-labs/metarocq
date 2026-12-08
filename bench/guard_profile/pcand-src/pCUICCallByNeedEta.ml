open All_Forall
open BasicAst
open BinNat
open BinNums
open BinPos
open Bool
open Byte
open ByteCompare
open CanonicalTries
open Datatypes
open Kernames
open List0
open ListDef
open Nat0
open PCUICAst
open PCUICEqualityDec
open PCUICPrimitive
open PCUICPrimitiveRed
open PCUICWfEnvEta
open PCUICWfUniverses
open PeanoNat
open PrimitiveOps
open Reflect
open ReflectEq
open String2pos
open Universes0
open Bytestring
open Config0

type __ = Obj.t

(** val cbn_key_succ : positive -> positive **)

let rec cbn_key_succ = function
| Coq_xI q -> Coq_xO (cbn_key_succ q)
| Coq_xO q -> Coq_xI q
| Coq_xH -> Coq_xO Coq_xH

(** val cbn_key_eqb : positive -> positive -> bool **)

let rec cbn_key_eqb p q =
  match p with
  | Coq_xI p0 -> (match q with
                  | Coq_xI q0 -> cbn_key_eqb p0 q0
                  | _ -> false)
  | Coq_xO p0 -> (match q with
                  | Coq_xO q0 -> cbn_key_eqb p0 q0
                  | _ -> false)
  | Coq_xH -> (match q with
               | Coq_xH -> true
               | _ -> false)

(** val cbn_key_of_succ_nat : nat -> positive **)

let rec cbn_key_of_succ_nat = function
| O -> Coq_xH
| S n0 -> cbn_key_succ (cbn_key_of_succ_nat n0)

(** val cbn_get2 :
    positive -> positive -> 'a1 PTree.t PTree.t -> 'a1 option **)

let cbn_get2 k1 k2 m =
  match PTree.get k1 m with
  | Some m2 -> PTree.get k2 m2
  | None -> None

(** val cbn_set2 :
    positive -> positive -> 'a1 -> 'a1 PTree.t PTree.t -> 'a1 PTree.t PTree.t **)

let cbn_set2 k1 k2 x m =
  let m2 = match PTree.get k1 m with
           | Some m2 -> m2
           | None -> PTree.empty in
  PTree.set k1 (PTree.set k2 x m2) m

type cbn_haddr =
  BinNums.positive
  (* singleton inductive, whose constructor was CbnHAddr *)

(** val cbn_haddr_eqb : cbn_haddr -> cbn_haddr -> bool **)

let cbn_haddr_eqb =
  Pos.eqb

type cbn_fuel =
| CbnFO
| CbnFS of (unit -> cbn_fuel)

(** val cbn_fuel_of_pos :
    BinNums.positive -> (unit -> cbn_fuel) -> cbn_fuel **)

let rec cbn_fuel_of_pos p k =
  match p with
  | BinNums.Coq_xI p0 ->
    CbnFS (fun _ -> cbn_fuel_of_pos p0 (fun _ -> cbn_fuel_of_pos p0 k))
  | BinNums.Coq_xO p0 -> cbn_fuel_of_pos p0 (fun _ -> cbn_fuel_of_pos p0 k)
  | BinNums.Coq_xH -> CbnFS k

(** val cbn_depth : cbn_fuel **)

let cbn_depth =
  cbn_fuel_of_pos (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    BinNums.Coq_xH))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (fun _ -> CbnFO)

(** val cbn_steps : coq_N **)

let cbn_steps =
  Npos (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xI
    (BinNums.Coq_xO (BinNums.Coq_xI (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xO (BinNums.Coq_xI
    (BinNums.Coq_xO (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    (BinNums.Coq_xO (BinNums.Coq_xI (BinNums.Coq_xI
    BinNums.Coq_xH)))))))))))))))))))))))))))))))

(** val cbn_gc_min : coq_N **)

let cbn_gc_min =
  Npos (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xI (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xI (BinNums.Coq_xO (BinNums.Coq_xO
    (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xI (BinNums.Coq_xO
    (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    BinNums.Coq_xH)))))))))))))))))))

(** val cbn_gc_room : coq_N -> coq_N **)

let cbn_gc_room live =
  N.succ (N.max (N.double live) cbn_gc_min)

type cbn_why =
| CbnWDepth
| CbnWSteps
| CbnWDangling
| CbnWBusy
| CbnWShape
| CbnWCtx
| CbnWDelta
| CbnWGcDangling
| CbnWGcFuel
| CbnWRoots

type 'a cbn_res =
| CbnCOk of 'a
| CbnCFail of cbn_why

type cbn_answer =
| CbnYes
| CbnNoRule
| CbnFail of cbn_why

type cbn_code_entry = { cbn_ce_term : term; cbn_ce_inst : Instance.t;
                        cbn_ce_wf : bool }

(** val cbn_inst_code : Instance.t -> term -> term **)

let cbn_inst_code u t0 =
  match u with
  | [] -> t0
  | _ :: _ -> subst_instance (subst_instance subst_instance_constr) u t0

type cbn_code = { cbn_c_entry : positive; cbn_c_path : positive;
                  cbn_c_term : term }

(** val cbn_path_nil : positive **)

let cbn_path_nil =
  Coq_xH

(** val cbn_wrap_bits :
    BinNums.positive -> positive -> nat -> positive * nat **)

let rec cbn_wrap_bits m p z =
  match m with
  | BinNums.Coq_xI m0 -> cbn_wrap_bits m0 (Coq_xI p) (S z)
  | BinNums.Coq_xO m0 -> cbn_wrap_bits m0 (Coq_xO p) (S z)
  | BinNums.Coq_xH -> ((Coq_xI p), z)

(** val cbn_wrap_zeros : nat -> positive -> positive **)

let rec cbn_wrap_zeros z p =
  match z with
  | O -> p
  | S z0 -> Coq_xO (cbn_wrap_zeros z0 p)

(** val cbn_path_push : coq_N -> positive -> positive **)

let cbn_path_push k p =
  let (q, z) = cbn_wrap_bits (N.succ_pos k) p O in cbn_wrap_zeros z q

(** val cbn_child : cbn_code -> coq_N -> term -> cbn_code **)

let cbn_child c k t0 =
  { cbn_c_entry = c.cbn_c_entry; cbn_c_path = (cbn_path_push k c.cbn_c_path);
    cbn_c_term = t0 }

(** val cbn_case_param_step : coq_N -> coq_N **)

let cbn_case_param_step i =
  N.add (Npos (BinNums.Coq_xO BinNums.Coq_xH)) (N.double i)

(** val cbn_case_branch_step : coq_N -> coq_N **)

let cbn_case_branch_step i =
  N.add (Npos (BinNums.Coq_xI BinNums.Coq_xH)) (N.double i)

(** val cbn_same_id : cbn_code -> cbn_code -> bool **)

let cbn_same_id c1 c2 =
  (&&) (cbn_key_eqb c1.cbn_c_entry c2.cbn_c_entry)
    (cbn_key_eqb c1.cbn_c_path c2.cbn_c_path)

(** val cbn_occ : nat -> term -> nat **)

let rec cbn_occ k = function
| Coq_tRel n -> if reflect_nat n k then S O else O
| Coq_tEvar (_, _) -> S (S O)
| Coq_tProd (_, d, b) ->
  Nat.min (S (S O)) (add (cbn_occ k d) (mul (S (S O)) (cbn_occ (S k) b)))
| Coq_tLambda (_, d, b) ->
  Nat.min (S (S O)) (add (cbn_occ k d) (mul (S (S O)) (cbn_occ (S k) b)))
| Coq_tLetIn (_, b, ty, body) ->
  Nat.min (S (S O))
    (add (add (cbn_occ k b) (cbn_occ k ty)) (cbn_occ (S k) body))
| Coq_tApp (f, a) -> Nat.min (S (S O)) (add (cbn_occ k f) (cbn_occ k a))
| Coq_tCase (_, p, c, brs) ->
  let pp = fold_left (fun n x -> add n (cbn_occ k x)) p.pparams O in
  let pr = cbn_occ (add k (length p.pcontext)) p.preturn in
  let bm =
    fold_left (fun m b ->
      Nat.max m (cbn_occ (add k (length b.bcontext)) b.bbody)) brs O
  in
  Nat.min (S (S O)) (add (add (add pp pr) (cbn_occ k c)) bm)
| Coq_tProj (_, c) -> cbn_occ k c
| Coq_tFix (m, _) ->
  let n = length m in
  if existsb (fun d ->
       (||) (negb (reflect_nat (cbn_occ k d.dtype) O))
         (negb (reflect_nat (cbn_occ (add k n) d.dbody) O)))
       m
  then S (S O)
  else O
| Coq_tCoFix (m, _) ->
  let n = length m in
  if existsb (fun d ->
       (||) (negb (reflect_nat (cbn_occ k d.dtype) O))
         (negb (reflect_nat (cbn_occ (add k n) d.dbody) O)))
       m
  then S (S O)
  else O
| _ -> O

(** val cbn_hmask : coq_N **)

let cbn_hmask =
  Npos (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
    BinNums.Coq_xH))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

(** val cbn_hmix : coq_N -> coq_N -> coq_N **)

let cbn_hmix h x =
  N.coq_land
    (N.add
      (N.sub
        (N.shiftl h (Npos (BinNums.Coq_xI (BinNums.Coq_xO BinNums.Coq_xH))))
        h)
      x)
    cbn_hmask

(** val cbn_hash_string : coq_N -> String.t -> coq_N **)

let rec cbn_hash_string h = function
| String.EmptyString -> h
| String.String (b, s0) -> cbn_hash_string (cbn_hmix h (ByteN.to_N b)) s0

(** val cbn_thash : term -> coq_N **)

let rec cbn_thash = function
| Coq_tRel n -> cbn_hmix (Npos BinNums.Coq_xH) (N.of_nat n)
| Coq_tVar _ -> Npos (BinNums.Coq_xO BinNums.Coq_xH)
| Coq_tEvar (n, l) ->
  fold_left (fun h x -> cbn_hmix h (cbn_thash x)) l
    (cbn_hmix (Npos (BinNums.Coq_xI BinNums.Coq_xH)) (N.of_nat n))
| Coq_tSort _ -> Npos (BinNums.Coq_xO (BinNums.Coq_xO BinNums.Coq_xH))
| Coq_tProd (_, a, b) ->
  cbn_hmix
    (cbn_hmix (Npos (BinNums.Coq_xI (BinNums.Coq_xO BinNums.Coq_xH)))
      (cbn_thash a))
    (cbn_thash b)
| Coq_tLambda (_, a, b) ->
  cbn_hmix
    (cbn_hmix (Npos (BinNums.Coq_xO (BinNums.Coq_xI BinNums.Coq_xH)))
      (cbn_thash a))
    (cbn_thash b)
| Coq_tLetIn (_, b, ty, body) ->
  cbn_hmix
    (cbn_hmix
      (cbn_hmix (Npos (BinNums.Coq_xI (BinNums.Coq_xI BinNums.Coq_xH)))
        (cbn_thash b))
      (cbn_thash ty))
    (cbn_thash body)
| Coq_tApp (f, a) ->
  cbn_hmix
    (cbn_hmix (Npos (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
      BinNums.Coq_xH)))) (cbn_thash f))
    (cbn_thash a)
| Coq_tConst (kn, _) ->
  cbn_hash_string (Npos (BinNums.Coq_xI (BinNums.Coq_xO (BinNums.Coq_xO
    BinNums.Coq_xH)))) (snd kn)
| Coq_tInd (i, _) ->
  cbn_hmix
    (cbn_hash_string (Npos (BinNums.Coq_xO (BinNums.Coq_xI (BinNums.Coq_xO
      BinNums.Coq_xH)))) (snd i.inductive_mind))
    (N.of_nat i.inductive_ind)
| Coq_tConstruct (i, n, _) ->
  cbn_hmix
    (cbn_hmix
      (cbn_hash_string (Npos (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xO
        BinNums.Coq_xH)))) (snd i.inductive_mind))
      (N.of_nat i.inductive_ind))
    (N.of_nat n)
| Coq_tCase (_, p, c, brs) ->
  let h =
    fold_left (fun h x -> cbn_hmix h (cbn_thash x)) p.pparams
      (cbn_hmix (Npos (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xI
        BinNums.Coq_xH)))) (N.of_nat (length brs)))
  in
  let h0 = cbn_hmix (cbn_hmix h (cbn_thash p.preturn)) (cbn_thash c) in
  fold_left (fun h1 b -> cbn_hmix h1 (cbn_thash b.bbody)) brs h0
| Coq_tProj (p, c) ->
  cbn_hmix
    (cbn_hmix (Npos (BinNums.Coq_xI (BinNums.Coq_xO (BinNums.Coq_xI
      BinNums.Coq_xH)))) (N.of_nat p.proj_arg))
    (cbn_thash c)
| Coq_tFix (m, i) ->
  fold_left (fun h d ->
    cbn_hmix (cbn_hmix h (cbn_thash d.dtype)) (cbn_thash d.dbody)) m
    (cbn_hmix (Npos (BinNums.Coq_xO (BinNums.Coq_xI (BinNums.Coq_xI
      BinNums.Coq_xH)))) (N.of_nat i))
| Coq_tCoFix (m, i) ->
  fold_left (fun h d ->
    cbn_hmix (cbn_hmix h (cbn_thash d.dtype)) (cbn_thash d.dbody)) m
    (cbn_hmix (Npos (BinNums.Coq_xI (BinNums.Coq_xI (BinNums.Coq_xI
      BinNums.Coq_xH)))) (N.of_nat i))
| Coq_tPrim _ ->
  Npos (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO (BinNums.Coq_xO
    BinNums.Coq_xH))))

type cbn_slot =
| CbnSAddr of cbn_haddr
| CbnSInl of cbn_slot list * nat * nat * cbn_code

type cbn_env = { cbn_ev_vals : cbn_slot list; cbn_ev_nvals : nat;
                 cbn_ev_goff : nat }

(** val cbn_env_empty : cbn_env **)

let cbn_env_empty =
  { cbn_ev_vals = []; cbn_ev_nvals = O; cbn_ev_goff = O }

(** val cbn_env_push : cbn_slot -> cbn_env -> cbn_env **)

let cbn_env_push x e =
  { cbn_ev_vals = (x :: e.cbn_ev_vals); cbn_ev_nvals = (S e.cbn_ev_nvals);
    cbn_ev_goff = e.cbn_ev_goff }

(** val cbn_env_push_addrs : cbn_haddr list -> cbn_env -> cbn_env **)

let cbn_env_push_addrs l e =
  fold_left (fun e0 a -> cbn_env_push (CbnSAddr a) e0) l e

type cbn_neutral =
| CbnNVar of nat
| CbnNConst of term

type cbn_value =
| CbnVCon of term * cbn_haddr list
| CbnVLam of cbn_env * cbn_code
| CbnVFix of cbn_env * cbn_code * nat * cbn_haddr list
| CbnVStuckFix of cbn_env * cbn_code * nat * cbn_haddr list
| CbnVNeu of cbn_neutral * cbn_haddr list
| CbnVOpen of cbn_env * cbn_code
| CbnVStuck of cbn_env * cbn_code * cbn_haddr list

type cbn_cell =
| CbnCSusp of cbn_slot list * nat * nat * cbn_code
| CbnCDone of cbn_value
| CbnCBusy
| CbnCFwd of cbn_haddr

type cbn_root =
| CbnRA of cbn_haddr
| CbnRSl of cbn_slot
| CbnRE of cbn_env
| CbnRV of cbn_value
| CbnRSk of cbn_slot list
| CbnRSp of cbn_haddr list
| CbnRC of cbn_cell

(** val cbn_spine_of : cbn_value -> cbn_haddr list **)

let cbn_spine_of = function
| CbnVCon (_, sp) -> sp
| CbnVFix (_, _, _, sp) -> sp
| CbnVStuckFix (_, _, _, sp) -> sp
| CbnVNeu (_, sp) -> sp
| CbnVStuck (_, _, sp) -> sp
| _ -> []

(** val cbn_add_spine : cbn_value -> cbn_haddr list -> cbn_value option **)

let cbn_add_spine v l =
  match v with
  | CbnVCon (h, sp) -> Some (CbnVCon (h, (app sp l)))
  | CbnVStuckFix (e, c, i, sp) -> Some (CbnVStuckFix (e, c, i, (app sp l)))
  | CbnVNeu (h, sp) -> Some (CbnVNeu (h, (app sp l)))
  | CbnVStuck (e, c, sp) -> Some (CbnVStuck (e, c, (app sp l)))
  | _ -> None

(** val cbn_rn_slot :
    (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_slot -> 'a1 ->
    (cbn_slot * 'a1) cbn_res **)

let rec cbn_rn_slot f x g =
  match x with
  | CbnSAddr a ->
    (match f a g with
     | CbnCOk x0 -> let (a0, g0) = x0 in CbnCOk ((CbnSAddr a0), g0)
     | CbnCFail w -> CbnCFail w)
  | CbnSInl (vs, n, o, c) ->
    let go =
      let rec go l g0 =
        match l with
        | [] -> CbnCOk ([], g0)
        | y :: l0 ->
          (match cbn_rn_slot f y g0 with
           | CbnCOk x0 ->
             let (y0, g1) = x0 in
             (match go l0 g1 with
              | CbnCOk x1 -> let (l1, g2) = x1 in CbnCOk ((y0 :: l1), g2)
              | CbnCFail w -> CbnCFail w)
           | CbnCFail w -> CbnCFail w)
      in go
    in
    (match go vs g with
     | CbnCOk x0 ->
       let (vs0, g0) = x0 in CbnCOk ((CbnSInl (vs0, n, o, c)), g0)
     | CbnCFail w -> CbnCFail w)

(** val cbn_rn_slots :
    (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_slot list -> 'a1
    -> (cbn_slot list * 'a1) cbn_res **)

let rec cbn_rn_slots f l g =
  match l with
  | [] -> CbnCOk ([], g)
  | y :: l0 ->
    (match cbn_rn_slot f y g with
     | CbnCOk x ->
       let (y0, g0) = x in
       (match cbn_rn_slots f l0 g0 with
        | CbnCOk x0 -> let (l1, g1) = x0 in CbnCOk ((y0 :: l1), g1)
        | CbnCFail w -> CbnCFail w)
     | CbnCFail w -> CbnCFail w)

(** val cbn_rn_addrs :
    (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_haddr list -> 'a1
    -> (cbn_haddr list * 'a1) cbn_res **)

let rec cbn_rn_addrs f l g =
  match l with
  | [] -> CbnCOk ([], g)
  | a :: l0 ->
    (match f a g with
     | CbnCOk x ->
       let (a0, g0) = x in
       (match cbn_rn_addrs f l0 g0 with
        | CbnCOk x0 -> let (l1, g1) = x0 in CbnCOk ((a0 :: l1), g1)
        | CbnCFail w -> CbnCFail w)
     | CbnCFail w -> CbnCFail w)

(** val cbn_rn_env :
    (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_env -> 'a1 ->
    (cbn_env * 'a1) cbn_res **)

let cbn_rn_env f e g =
  match cbn_rn_slots f e.cbn_ev_vals g with
  | CbnCOk x ->
    let (vs, g0) = x in
    CbnCOk ({ cbn_ev_vals = vs; cbn_ev_nvals = e.cbn_ev_nvals; cbn_ev_goff =
    e.cbn_ev_goff }, g0)
  | CbnCFail w -> CbnCFail w

(** val cbn_rn_value :
    (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_value -> 'a1 ->
    (cbn_value * 'a1) cbn_res **)

let cbn_rn_value f v g =
  match v with
  | CbnVCon (h, sp) ->
    (match cbn_rn_addrs f sp g with
     | CbnCOk x -> let (sp0, g0) = x in CbnCOk ((CbnVCon (h, sp0)), g0)
     | CbnCFail w -> CbnCFail w)
  | CbnVLam (e, c) ->
    (match cbn_rn_env f e g with
     | CbnCOk x -> let (e0, g0) = x in CbnCOk ((CbnVLam (e0, c)), g0)
     | CbnCFail w -> CbnCFail w)
  | CbnVFix (e, c, i, sp) ->
    (match cbn_rn_env f e g with
     | CbnCOk x ->
       let (e0, g0) = x in
       (match cbn_rn_addrs f sp g0 with
        | CbnCOk x0 ->
          let (sp0, g1) = x0 in CbnCOk ((CbnVFix (e0, c, i, sp0)), g1)
        | CbnCFail w -> CbnCFail w)
     | CbnCFail w -> CbnCFail w)
  | CbnVStuckFix (e, c, i, sp) ->
    (match cbn_rn_env f e g with
     | CbnCOk x ->
       let (e0, g0) = x in
       (match cbn_rn_addrs f sp g0 with
        | CbnCOk x0 ->
          let (sp0, g1) = x0 in CbnCOk ((CbnVStuckFix (e0, c, i, sp0)), g1)
        | CbnCFail w -> CbnCFail w)
     | CbnCFail w -> CbnCFail w)
  | CbnVNeu (h, sp) ->
    (match cbn_rn_addrs f sp g with
     | CbnCOk x -> let (sp0, g0) = x in CbnCOk ((CbnVNeu (h, sp0)), g0)
     | CbnCFail w -> CbnCFail w)
  | CbnVOpen (e, c) ->
    (match cbn_rn_env f e g with
     | CbnCOk x -> let (e0, g0) = x in CbnCOk ((CbnVOpen (e0, c)), g0)
     | CbnCFail w -> CbnCFail w)
  | CbnVStuck (e, c, sp) ->
    (match cbn_rn_env f e g with
     | CbnCOk x ->
       let (e0, g0) = x in
       (match cbn_rn_addrs f sp g0 with
        | CbnCOk x0 ->
          let (sp0, g1) = x0 in CbnCOk ((CbnVStuck (e0, c, sp0)), g1)
        | CbnCFail w -> CbnCFail w)
     | CbnCFail w -> CbnCFail w)

(** val cbn_rn_cell :
    (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_cell -> 'a1 ->
    (cbn_cell * 'a1) cbn_res **)

let cbn_rn_cell f cl g =
  match cl with
  | CbnCSusp (vs, n, o, c) ->
    (match cbn_rn_slots f vs g with
     | CbnCOk x -> let (vs0, g0) = x in CbnCOk ((CbnCSusp (vs0, n, o, c)), g0)
     | CbnCFail w -> CbnCFail w)
  | CbnCDone v ->
    (match cbn_rn_value f v g with
     | CbnCOk x -> let (v0, g0) = x in CbnCOk ((CbnCDone v0), g0)
     | CbnCFail w -> CbnCFail w)
  | CbnCBusy -> CbnCOk (CbnCBusy, g)
  | CbnCFwd a ->
    (match f a g with
     | CbnCOk x -> let (a0, g0) = x in CbnCOk ((CbnCFwd a0), g0)
     | CbnCFail w -> CbnCFail w)

(** val cbn_rn_root :
    (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_root -> 'a1 ->
    (cbn_root * 'a1) cbn_res **)

let cbn_rn_root f r g =
  match r with
  | CbnRA a ->
    (match f a g with
     | CbnCOk x -> let (a0, g0) = x in CbnCOk ((CbnRA a0), g0)
     | CbnCFail w -> CbnCFail w)
  | CbnRSl x ->
    (match cbn_rn_slot f x g with
     | CbnCOk x0 -> let (x1, g0) = x0 in CbnCOk ((CbnRSl x1), g0)
     | CbnCFail w -> CbnCFail w)
  | CbnRE e ->
    (match cbn_rn_env f e g with
     | CbnCOk x -> let (e0, g0) = x in CbnCOk ((CbnRE e0), g0)
     | CbnCFail w -> CbnCFail w)
  | CbnRV v ->
    (match cbn_rn_value f v g with
     | CbnCOk x -> let (v0, g0) = x in CbnCOk ((CbnRV v0), g0)
     | CbnCFail w -> CbnCFail w)
  | CbnRSk l ->
    (match cbn_rn_slots f l g with
     | CbnCOk x -> let (l0, g0) = x in CbnCOk ((CbnRSk l0), g0)
     | CbnCFail w -> CbnCFail w)
  | CbnRSp l ->
    (match cbn_rn_addrs f l g with
     | CbnCOk x -> let (l0, g0) = x in CbnCOk ((CbnRSp l0), g0)
     | CbnCFail w -> CbnCFail w)
  | CbnRC c ->
    (match cbn_rn_cell f c g with
     | CbnCOk x -> let (c0, g0) = x in CbnCOk ((CbnRC c0), g0)
     | CbnCFail w -> CbnCFail w)

(** val cbn_rn_roots :
    (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_root list -> 'a1
    -> (cbn_root list * 'a1) cbn_res **)

let rec cbn_rn_roots f l g =
  match l with
  | [] -> CbnCOk ([], g)
  | r :: l0 ->
    (match cbn_rn_root f r g with
     | CbnCOk x ->
       let (r0, g0) = x in
       (match cbn_rn_roots f l0 g0 with
        | CbnCOk x0 -> let (l1, g1) = x0 in CbnCOk ((r0 :: l1), g1)
        | CbnCFail w -> CbnCFail w)
     | CbnCFail w -> CbnCFail w)

(** val cbn_rn_tree' :
    (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_haddr PTree.tree'
    -> 'a1 -> (cbn_haddr PTree.tree' * 'a1) cbn_res **)

let rec cbn_rn_tree' f m g =
  match m with
  | PTree.Node001 r ->
    (match cbn_rn_tree' f r g with
     | CbnCOk x -> let (r0, g0) = x in CbnCOk ((PTree.Node001 r0), g0)
     | CbnCFail w -> CbnCFail w)
  | PTree.Node010 x ->
    (match f x g with
     | CbnCOk x0 -> let (x1, g0) = x0 in CbnCOk ((PTree.Node010 x1), g0)
     | CbnCFail w -> CbnCFail w)
  | PTree.Node011 (x, r) ->
    (match f x g with
     | CbnCOk x0 ->
       let (x1, g0) = x0 in
       (match cbn_rn_tree' f r g0 with
        | CbnCOk x2 ->
          let (r0, g1) = x2 in CbnCOk ((PTree.Node011 (x1, r0)), g1)
        | CbnCFail w -> CbnCFail w)
     | CbnCFail w -> CbnCFail w)
  | PTree.Node100 l ->
    (match cbn_rn_tree' f l g with
     | CbnCOk x -> let (l0, g0) = x in CbnCOk ((PTree.Node100 l0), g0)
     | CbnCFail w -> CbnCFail w)
  | PTree.Node101 (l, r) ->
    (match cbn_rn_tree' f l g with
     | CbnCOk x ->
       let (l0, g0) = x in
       (match cbn_rn_tree' f r g0 with
        | CbnCOk x0 ->
          let (r0, g1) = x0 in CbnCOk ((PTree.Node101 (l0, r0)), g1)
        | CbnCFail w -> CbnCFail w)
     | CbnCFail w -> CbnCFail w)
  | PTree.Node110 (l, x) ->
    (match cbn_rn_tree' f l g with
     | CbnCOk x0 ->
       let (l0, g0) = x0 in
       (match f x g0 with
        | CbnCOk x1 ->
          let (x2, g1) = x1 in CbnCOk ((PTree.Node110 (l0, x2)), g1)
        | CbnCFail w -> CbnCFail w)
     | CbnCFail w -> CbnCFail w)
  | PTree.Node111 (l, x, r) ->
    (match cbn_rn_tree' f l g with
     | CbnCOk x0 ->
       let (l0, g0) = x0 in
       (match f x g0 with
        | CbnCOk x1 ->
          let (x2, g1) = x1 in
          (match cbn_rn_tree' f r g1 with
           | CbnCOk x3 ->
             let (r0, g2) = x3 in CbnCOk ((PTree.Node111 (l0, x2, r0)), g2)
           | CbnCFail w -> CbnCFail w)
        | CbnCFail w -> CbnCFail w)
     | CbnCFail w -> CbnCFail w)

(** val cbn_rn_ptree :
    (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_haddr PTree.t ->
    'a1 -> (cbn_haddr PTree.t * 'a1) cbn_res **)

let cbn_rn_ptree f m g =
  match m with
  | PTree.Empty -> CbnCOk (PTree.Empty, g)
  | PTree.Nodes m0 ->
    (match cbn_rn_tree' f m0 g with
     | CbnCOk x -> let (m1, g0) = x in CbnCOk ((PTree.Nodes m1), g0)
     | CbnCFail w -> CbnCFail w)

type 'a cbn_btree =
| CbnBLeaf of 'a
| CbnBNode of 'a cbn_btree * 'a cbn_btree
| CbnBEmpty

type 'a cbn_digit =
| CbnDZero
| CbnDOne of 'a cbn_btree

type 'a cbn_bheap = 'a cbn_digit list

(** val cbn_bh_carry : 'a1 cbn_btree -> 'a1 cbn_bheap -> 'a1 cbn_bheap **)

let rec cbn_bh_carry t0 = function
| [] -> (CbnDOne t0) :: []
| c :: h0 ->
  (match c with
   | CbnDZero -> (CbnDOne t0) :: h0
   | CbnDOne t' -> CbnDZero :: (cbn_bh_carry (CbnBNode (t', t0)) h0))

(** val cbn_bh_cons : 'a1 -> 'a1 cbn_bheap -> 'a1 cbn_bheap **)

let cbn_bh_cons x h =
  cbn_bh_carry (CbnBLeaf x) h

(** val cbn_bh_holes : BinNums.positive -> 'a1 cbn_bheap **)

let rec cbn_bh_holes = function
| BinNums.Coq_xI p0 -> (CbnDOne CbnBEmpty) :: (cbn_bh_holes p0)
| BinNums.Coq_xO p0 -> CbnDZero :: (cbn_bh_holes p0)
| BinNums.Coq_xH -> (CbnDOne CbnBEmpty) :: []

type cbn_bpath =
| CbnPEnd
| CbnPL of cbn_bpath
| CbnPR of cbn_bpath

(** val cbn_bh_top :
    'a1 cbn_bheap -> cbn_bpath -> ('a1 cbn_btree * cbn_bpath) option -> ('a1
    cbn_btree * cbn_bpath) option **)

let rec cbn_bh_top h acc cand =
  match h with
  | [] -> cand
  | c :: h0 ->
    (match c with
     | CbnDZero -> cbn_bh_top h0 (CbnPL acc) cand
     | CbnDOne t0 -> cbn_bh_top h0 (CbnPL acc) (Some (t0, acc)))

(** val cbn_bh_scan :
    BinNums.positive -> 'a1 cbn_bheap -> cbn_bpath -> ('a1
    cbn_btree * cbn_bpath) option -> ('a1 cbn_btree * cbn_bpath) option **)

let rec cbn_bh_scan p h acc cand =
  match p with
  | BinNums.Coq_xI p0 ->
    (match h with
     | [] -> None
     | c :: h0 ->
       (match c with
        | CbnDZero -> cbn_bh_scan p0 h0 (CbnPR acc) None
        | CbnDOne _ -> cbn_bh_scan p0 h0 (CbnPR acc) cand))
  | BinNums.Coq_xO p0 ->
    (match h with
     | [] -> None
     | c :: h0 ->
       (match c with
        | CbnDZero -> cbn_bh_scan p0 h0 (CbnPL acc) cand
        | CbnDOne t0 -> cbn_bh_scan p0 h0 (CbnPL acc) (Some (t0, acc))))
  | BinNums.Coq_xH ->
    (match h with
     | [] -> None
     | c :: h0 ->
       (match c with
        | CbnDZero -> cbn_bh_top h0 (CbnPR acc) None
        | CbnDOne _ -> cbn_bh_top h0 (CbnPR acc) cand))

(** val cbn_bh_find :
    cbn_haddr -> 'a1 cbn_bheap -> ('a1 cbn_btree * cbn_bpath) option **)

let cbn_bh_find a h =
  cbn_bh_scan a h CbnPEnd None

(** val cbn_bt_get : cbn_bpath -> 'a1 cbn_btree -> 'a1 option **)

let rec cbn_bt_get q t0 =
  match q with
  | CbnPEnd -> (match t0 with
                | CbnBLeaf x -> Some x
                | _ -> None)
  | CbnPL q0 -> (match t0 with
                 | CbnBNode (l, _) -> cbn_bt_get q0 l
                 | _ -> None)
  | CbnPR q0 -> (match t0 with
                 | CbnBNode (_, r) -> cbn_bt_get q0 r
                 | _ -> None)

(** val cbn_bt_set :
    cbn_bpath -> 'a1 -> 'a1 cbn_btree -> 'a1 cbn_btree option **)

let rec cbn_bt_set q x t0 =
  match q with
  | CbnPEnd -> (match t0 with
                | CbnBLeaf _ -> Some (CbnBLeaf x)
                | _ -> None)
  | CbnPL q0 ->
    (match t0 with
     | CbnBNode (l, r) ->
       option_map (fun l0 -> CbnBNode (l0, r)) (cbn_bt_set q0 x l)
     | _ -> None)
  | CbnPR q0 ->
    (match t0 with
     | CbnBNode (l, r) ->
       option_map (fun r0 -> CbnBNode (l, r0)) (cbn_bt_set q0 x r)
     | _ -> None)

(** val cbn_bh_put :
    cbn_bpath -> 'a1 cbn_btree -> 'a1 cbn_bheap -> 'a1 cbn_bheap option **)

let rec cbn_bh_put q t0 h =
  match q with
  | CbnPEnd ->
    (match h with
     | [] -> None
     | c :: h0 ->
       (match c with
        | CbnDZero -> None
        | CbnDOne _ -> Some ((CbnDOne t0) :: h0)))
  | CbnPL q0 ->
    (match h with
     | [] -> None
     | d :: h0 -> option_map (fun x -> d :: x) (cbn_bh_put q0 t0 h0))
  | CbnPR q0 ->
    (match h with
     | [] -> None
     | d :: h0 -> option_map (fun x -> d :: x) (cbn_bh_put q0 t0 h0))

(** val cbn_bh_get : cbn_haddr -> 'a1 cbn_bheap -> 'a1 option **)

let cbn_bh_get a h =
  match cbn_bh_find a h with
  | Some p -> let (t0, q) = p in cbn_bt_get q t0
  | None -> None

(** val cbn_bh_upd :
    cbn_haddr -> 'a1 -> 'a1 cbn_bheap -> 'a1 cbn_bheap option **)

let cbn_bh_upd a x h =
  match cbn_bh_find a h with
  | Some p ->
    let (t0, q) = p in
    (match cbn_bt_set q x t0 with
     | Some t1 -> cbn_bh_put q t1 h
     | None -> None)
  | None -> None

type cbn_delta_memo =
| CbnDAxiom
| CbnDBody of term * ((Instance.t * positive) * term) list

(** val cbn_dirpath_eqb : dirpath -> dirpath -> bool **)

let rec cbn_dirpath_eqb d1 d2 =
  match d1 with
  | [] -> (match d2 with
           | [] -> true
           | _ :: _ -> false)
  | x :: d3 ->
    (match d2 with
     | [] -> false
     | y :: d4 -> (&&) (String.eqb x y) (cbn_dirpath_eqb d3 d4))

(** val cbn_modpath_eqb : modpath -> modpath -> bool **)

let rec cbn_modpath_eqb m1 m2 =
  match m1 with
  | MPfile d1 ->
    (match m2 with
     | MPfile d2 -> cbn_dirpath_eqb d1 d2
     | _ -> false)
  | MPbound (d1, i1, k1) ->
    (match m2 with
     | MPbound (d2, i2, k2) ->
       (&&) ((&&) (String.eqb i1 i2) (Nat.eqb k1 k2)) (cbn_dirpath_eqb d1 d2)
     | _ -> false)
  | MPdot (m3, i1) ->
    (match m2 with
     | MPdot (m4, i2) -> (&&) (String.eqb i1 i2) (cbn_modpath_eqb m3 m4)
     | _ -> false)

(** val cbn_inductive_eqb : inductive -> inductive -> bool **)

let cbn_inductive_eqb i1 i2 =
  (&&)
    ((&&) (Nat.eqb i1.inductive_ind i2.inductive_ind)
      (String.eqb (snd i1.inductive_mind) (snd i2.inductive_mind)))
    (cbn_modpath_eqb (fst i1.inductive_mind) (fst i2.inductive_mind))

(** val cbn_case_info_eqb : case_info -> case_info -> bool **)

let cbn_case_info_eqb c1 c2 =
  (&&)
    ((&&)
      ((&&) (cbn_inductive_eqb c1.ci_ind c2.ci_ind)
        (Nat.eqb c1.ci_npar c2.ci_npar))
      (reflect_relevance c1.ci_relevance c2.ci_relevance))
    (Bool.eqb c1.ci_cofix_nondep c2.ci_cofix_nondep)

type cbn_dtrie =
| CbnDTNil
| CbnDTNode of (modpath * cbn_delta_memo) list * cbn_dtrie * cbn_dtrie

(** val cbn_dt_child : bool -> cbn_dtrie -> cbn_dtrie **)

let cbn_dt_child b = function
| CbnDTNil -> CbnDTNil
| CbnDTNode (_, z, o) -> if b then o else z

(** val cbn_dt_byte : byte -> cbn_dtrie -> cbn_dtrie **)

let cbn_dt_byte x t0 =
  let (b0, p) = to_bits x in
  let (b1, p0) = p in
  let (b2, p1) = p0 in
  let (b3, p2) = p1 in
  let (b4, p3) = p2 in
  let (b5, p4) = p3 in
  let (b6, b7) = p4 in
  cbn_dt_child b7
    (cbn_dt_child b6
      (cbn_dt_child b5
        (cbn_dt_child b4
          (cbn_dt_child b3
            (cbn_dt_child b2 (cbn_dt_child b1 (cbn_dt_child b0 t0)))))))

(** val cbn_dt_walk : String.t -> cbn_dtrie -> cbn_dtrie **)

let rec cbn_dt_walk s t0 =
  match s with
  | String.EmptyString -> t0
  | String.String (x, s0) -> cbn_dt_walk s0 (cbn_dt_byte x t0)

(** val cbn_mp_find :
    modpath -> (modpath * cbn_delta_memo) list -> cbn_delta_memo option **)

let rec cbn_mp_find mp = function
| [] -> None
| p :: l0 ->
  let (mp', d) = p in
  if cbn_modpath_eqb mp mp' then Some d else cbn_mp_find mp l0

(** val cbn_dt_find : kername -> cbn_dtrie -> cbn_delta_memo option **)

let cbn_dt_find kn t0 =
  match cbn_dt_walk (snd kn) t0 with
  | CbnDTNil -> None
  | CbnDTNode (here, _, _) -> cbn_mp_find (fst kn) here

(** val cbn_dt_upd_child :
    bool -> (cbn_dtrie -> cbn_dtrie) -> cbn_dtrie -> cbn_dtrie **)

let cbn_dt_upd_child b f = function
| CbnDTNil ->
  if b
  then CbnDTNode ([], CbnDTNil, (f CbnDTNil))
  else CbnDTNode ([], (f CbnDTNil), CbnDTNil)
| CbnDTNode (h, z, o) ->
  if b then CbnDTNode (h, z, (f o)) else CbnDTNode (h, (f z), o)

(** val cbn_dt_upd_byte :
    byte -> (cbn_dtrie -> cbn_dtrie) -> cbn_dtrie -> cbn_dtrie **)

let cbn_dt_upd_byte x f t0 =
  let (b0, p) = to_bits x in
  let (b1, p0) = p in
  let (b2, p1) = p0 in
  let (b3, p2) = p1 in
  let (b4, p3) = p2 in
  let (b5, p4) = p3 in
  let (b6, b7) = p4 in
  cbn_dt_upd_child b0
    (cbn_dt_upd_child b1
      (cbn_dt_upd_child b2
        (cbn_dt_upd_child b3
          (cbn_dt_upd_child b4
            (cbn_dt_upd_child b5
              (cbn_dt_upd_child b6 (cbn_dt_upd_child b7 f)))))))
    t0

(** val cbn_dt_upd :
    String.t -> (cbn_dtrie -> cbn_dtrie) -> cbn_dtrie -> cbn_dtrie **)

let rec cbn_dt_upd s f t0 =
  match s with
  | String.EmptyString -> f t0
  | String.String (x, s0) -> cbn_dt_upd_byte x (cbn_dt_upd s0 f) t0

(** val cbn_mp_set :
    modpath -> cbn_delta_memo -> (modpath * cbn_delta_memo) list ->
    (modpath * cbn_delta_memo) list **)

let rec cbn_mp_set mp d = function
| [] -> (mp, d) :: []
| p :: l0 ->
  let (mp', d') = p in
  if cbn_modpath_eqb mp mp'
  then (mp, d) :: l0
  else (mp', d') :: (cbn_mp_set mp d l0)

(** val cbn_dt_add : kername -> cbn_delta_memo -> cbn_dtrie -> cbn_dtrie **)

let cbn_dt_add kn d t0 =
  cbn_dt_upd (snd kn) (fun t1 ->
    match t1 with
    | CbnDTNil -> CbnDTNode ((((fst kn), d) :: []), CbnDTNil, CbnDTNil)
    | CbnDTNode (h, z, o) -> CbnDTNode ((cbn_mp_set (fst kn) d h), z, o)) t0

type cbn_memo = { cbn_m_codes : cbn_code_entry PTree.t;
                  cbn_m_ncode : positive; cbn_m_delta : cbn_dtrie;
                  cbn_m_once : bool PTree.t PTree.t;
                  cbn_m_hash : coq_N PTree.t PTree.t;
                  cbn_m_ceq : bool PTree.t PTree.t PTree.t PTree.t }

type cbn_state = { cbn_st_heap : cbn_cell cbn_bheap;
                   cbn_st_next : BinNums.positive; cbn_st_room : coq_N;
                   cbn_st_steps : coq_N; cbn_st_gam : cbn_haddr PTree.t;
                   cbn_st_memo : cbn_memo }

(** val cbn_memo_empty : cbn_memo **)

let cbn_memo_empty =
  { cbn_m_codes = PTree.empty; cbn_m_ncode = Coq_xH; cbn_m_delta = CbnDTNil;
    cbn_m_once = PTree.empty; cbn_m_hash = PTree.empty; cbn_m_ceq =
    PTree.empty }

(** val cbn_init : cbn_state **)

let cbn_init =
  { cbn_st_heap = (cbn_bh_holes BinNums.Coq_xH); cbn_st_next =
    BinNums.Coq_xH; cbn_st_room = (cbn_gc_room N0); cbn_st_steps = cbn_steps;
    cbn_st_gam = PTree.empty; cbn_st_memo = cbn_memo_empty }

(** val cbn_tick : cbn_state -> cbn_state option **)

let cbn_tick s =
  match s.cbn_st_steps with
  | N0 -> None
  | Npos p ->
    if Bet2428_probe.on then Stdlib.incr Bet2428_probe.machine_ticks;
    Some { cbn_st_heap = s.cbn_st_heap; cbn_st_next = s.cbn_st_next;
      cbn_st_room = s.cbn_st_room; cbn_st_steps = (N.pred (Npos p));
      cbn_st_gam = s.cbn_st_gam; cbn_st_memo = s.cbn_st_memo }

(** val cbn_heap_get : cbn_haddr -> cbn_state -> cbn_cell option **)

let cbn_heap_get a s =
  cbn_bh_get a s.cbn_st_heap

(** val cbn_heap_upd :
    cbn_haddr -> cbn_cell -> cbn_state -> cbn_state option **)

let cbn_heap_upd a c s =
  option_map (fun h -> { cbn_st_heap = h; cbn_st_next = s.cbn_st_next;
    cbn_st_room = s.cbn_st_room; cbn_st_steps = s.cbn_st_steps; cbn_st_gam =
    s.cbn_st_gam; cbn_st_memo = s.cbn_st_memo })
    (cbn_bh_upd a c s.cbn_st_heap)

(** val cbn_alloc_now : cbn_cell -> cbn_state -> cbn_haddr * cbn_state **)

let cbn_alloc_now c s =
  (s.cbn_st_next, { cbn_st_heap = (cbn_bh_cons c s.cbn_st_heap);
    cbn_st_next = (Pos.succ s.cbn_st_next); cbn_st_room =
    (N.pred s.cbn_st_room); cbn_st_steps = s.cbn_st_steps; cbn_st_gam =
    s.cbn_st_gam; cbn_st_memo = s.cbn_st_memo })

(** val cbn_set_memo : cbn_memo -> cbn_state -> cbn_state **)

let cbn_set_memo m s =
  { cbn_st_heap = s.cbn_st_heap; cbn_st_next = s.cbn_st_next; cbn_st_room =
    s.cbn_st_room; cbn_st_steps = s.cbn_st_steps; cbn_st_gam = s.cbn_st_gam;
    cbn_st_memo = m }

(** val cbn_set_gam : cbn_haddr PTree.t -> cbn_state -> cbn_state **)

let cbn_set_gam g s =
  { cbn_st_heap = s.cbn_st_heap; cbn_st_next = s.cbn_st_next; cbn_st_room =
    s.cbn_st_room; cbn_st_steps = s.cbn_st_steps; cbn_st_gam = g;
    cbn_st_memo = s.cbn_st_memo }

(** val cbn_memo_add_entry :
    cbn_code_entry -> cbn_memo -> positive * cbn_memo **)

let cbn_memo_add_entry e m =
  let i = m.cbn_m_ncode in
  (i, { cbn_m_codes = (PTree.set i e m.cbn_m_codes); cbn_m_ncode =
  (cbn_key_succ i); cbn_m_delta = m.cbn_m_delta; cbn_m_once = m.cbn_m_once;
  cbn_m_hash = m.cbn_m_hash; cbn_m_ceq = m.cbn_m_ceq })

(** val cbn_memo_set_delta : cbn_dtrie -> cbn_memo -> cbn_memo **)

let cbn_memo_set_delta d m =
  { cbn_m_codes = m.cbn_m_codes; cbn_m_ncode = m.cbn_m_ncode; cbn_m_delta =
    d; cbn_m_once = m.cbn_m_once; cbn_m_hash = m.cbn_m_hash; cbn_m_ceq =
    m.cbn_m_ceq }

(** val cbn_memo_set_once : bool PTree.t PTree.t -> cbn_memo -> cbn_memo **)

let cbn_memo_set_once o m =
  { cbn_m_codes = m.cbn_m_codes; cbn_m_ncode = m.cbn_m_ncode; cbn_m_delta =
    m.cbn_m_delta; cbn_m_once = o; cbn_m_hash = m.cbn_m_hash; cbn_m_ceq =
    m.cbn_m_ceq }

(** val cbn_memo_set_hash : coq_N PTree.t PTree.t -> cbn_memo -> cbn_memo **)

let cbn_memo_set_hash h m =
  { cbn_m_codes = m.cbn_m_codes; cbn_m_ncode = m.cbn_m_ncode; cbn_m_delta =
    m.cbn_m_delta; cbn_m_once = m.cbn_m_once; cbn_m_hash = h; cbn_m_ceq =
    m.cbn_m_ceq }

(** val cbn_memo_set_ceq :
    bool PTree.t PTree.t PTree.t PTree.t -> cbn_memo -> cbn_memo **)

let cbn_memo_set_ceq q m =
  { cbn_m_codes = m.cbn_m_codes; cbn_m_ncode = m.cbn_m_ncode; cbn_m_delta =
    m.cbn_m_delta; cbn_m_once = m.cbn_m_once; cbn_m_hash = m.cbn_m_hash;
    cbn_m_ceq = q }

type cbn_gc_state = { cbn_g_old : cbn_cell cbn_bheap;
                      cbn_g_heap : cbn_cell cbn_bheap;
                      cbn_g_next : BinNums.positive }

(** val cbn_gc_copy :
    cbn_fuel -> cbn_haddr -> cbn_gc_state -> (cbn_haddr * cbn_gc_state)
    cbn_res **)

let rec cbn_gc_copy f a g =
  match cbn_bh_get a g.cbn_g_old with
  | Some cl ->
    (match cl with
     | CbnCFwd a' -> CbnCOk (a', g)
     | _ ->
       (match f with
        | CbnFO -> CbnCFail CbnWGcFuel
        | CbnFS k ->
          (match cbn_rn_cell (cbn_gc_copy (k ())) cl g with
           | CbnCOk x ->
             let (cl0, g0) = x in
             let a' = g0.cbn_g_next in
             (match cbn_bh_upd a (CbnCFwd a') g0.cbn_g_old with
              | Some old ->
                CbnCOk (a', { cbn_g_old = old; cbn_g_heap =
                  (cbn_bh_cons cl0 g0.cbn_g_heap); cbn_g_next =
                  (Pos.succ g0.cbn_g_next) })
              | None -> CbnCFail CbnWGcDangling)
           | CbnCFail w -> CbnCFail w)))
  | None -> CbnCFail CbnWGcDangling

(** val cbn_collect :
    cbn_root list -> cbn_state -> (cbn_root list * cbn_state) cbn_res **)

let cbn_collect rs s =
  let onext = s.cbn_st_next in
  let copy = cbn_gc_copy (cbn_fuel_of_pos onext (fun _ -> CbnFO)) in
  let g = { cbn_g_old = s.cbn_st_heap; cbn_g_heap = (cbn_bh_holes onext);
    cbn_g_next = onext }
  in
  (match cbn_rn_ptree copy s.cbn_st_gam g with
   | CbnCOk x ->
     let (gm, g0) = x in
     (match cbn_rn_roots copy rs g0 with
      | CbnCOk x0 ->
        let (rs0, g1) = x0 in
        CbnCOk (rs0, { cbn_st_heap = g1.cbn_g_heap; cbn_st_next =
        g1.cbn_g_next; cbn_st_room =
        (cbn_gc_room (N.sub (Npos g1.cbn_g_next) (Npos onext)));
        cbn_st_steps = s.cbn_st_steps; cbn_st_gam = gm; cbn_st_memo =
        s.cbn_st_memo })
      | CbnCFail w -> CbnCFail w)
   | CbnCFail w -> CbnCFail w)

(** val cbn_gc_due : cbn_state -> bool **)

let cbn_gc_due s =
  match s.cbn_st_room with
  | N0 -> true
  | Npos _ -> false

(** val cbn_find_inst :
    Instance.t -> ((Instance.t * positive) * term) list -> (positive * term)
    option **)

let rec cbn_find_inst u = function
| [] -> None
| p :: l0 ->
  let (p0, t0) = p in
  let (u', i) = p0 in
  if Instance.eqb u u' then Some (i, t0) else cbn_find_inst u l0

(** val cbn_is_assum : term context_decl -> bool **)

let cbn_is_assum d =
  match d.decl_body with
  | Some _ -> false
  | None -> true

(** val cbn_case_ctx_ok :
    PCUICEnvironment.context -> PCUICEnvironment.context -> bool **)

let cbn_case_ctx_ok ctx1 ctx2 =
  forallb2 (fun d1 d2 ->
    (&&) ((&&) (cbn_is_assum d1) (cbn_is_assum d2))
      (eqb_decl_upto_names d1 d2))
    ctx1 ctx2

(** val cbn_list_set : 'a1 list -> nat -> 'a1 -> 'a1 list **)

let rec cbn_list_set l n x =
  match l with
  | [] -> []
  | y :: l0 ->
    (match n with
     | O -> x :: l0
     | S n0 -> y :: (cbn_list_set l0 n0 x))

(** val cbn_slot_lit : cbn_slot -> cbn_state -> prim_lit option **)

let cbn_slot_lit x s =
  match x with
  | CbnSAddr a ->
    (match cbn_heap_get a s with
     | Some c0 ->
       (match c0 with
        | CbnCDone v ->
          (match v with
           | CbnVOpen (_, c) -> lit_of_term c.cbn_c_term
           | _ -> None)
        | _ -> None)
     | None -> None)
  | CbnSInl (_, _, _, c) -> lit_of_term c.cbn_c_term

(** val cbn_slot_lits :
    cbn_slot list -> cbn_state -> (prim_lit list, nat * cbn_slot) sum **)

let rec cbn_slot_lits l s =
  match l with
  | [] -> Coq_inl []
  | x :: l0 ->
    (match cbn_slot_lit x s with
     | Some lt ->
       (match cbn_slot_lits l0 s with
        | Coq_inl ls -> Coq_inl (lt :: ls)
        | Coq_inr p -> let (i, y) = p in Coq_inr ((S i), y))
     | None -> Coq_inr (O, x))

(** val cbn_value_is_lit : cbn_value -> bool **)

let cbn_value_is_lit = function
| CbnVOpen (_, c) ->
  (match lit_of_term c.cbn_c_term with
   | Some _ -> true
   | None -> false)
| _ -> false

type cbn_prim_step =
| CbnPStuck
| CbnPFire of term * cbn_slot list
| CbnPForce of nat * cbn_slot

(** val cbn_wf_term_univs :
    checker_flags -> abstract_env_impl -> __ -> term -> bool **)

let cbn_wf_term_univs cf x_type x t0 =
  on_universes
    (abstract_env_ext_wf_universeb cf
      (abstract_env_impl_abstract_env_struct cf x_type) x)
    closedu t0

(** val cbn_cmp_term :
    checker_flags -> abstract_env_impl -> __ -> conv_pb -> nat -> term ->
    term -> bool **)

let cbn_cmp_term cf x_type x pb napp t0 u =
  (&&)
    ((&&) (cbn_wf_term_univs cf x_type x t0)
      (cbn_wf_term_univs cf x_type x u))
    (eqb_term_upto_univ_napp
      (abstract_env_compare_universe cf
        (abstract_env_impl_abstract_env_struct cf x_type) x)
      (abstract_env_compare_sort cf
        (abstract_env_impl_abstract_env_struct cf x_type) x)
      (compare_global_instance
        ((abstract_env_impl_abstract_env_struct cf x_type).abstract_env_lookup
          x)
        (abstract_env_compare_universe cf
          (abstract_env_impl_abstract_env_struct cf x_type) x))
      pb napp t0 u)

(** val cbn_cmp_sort :
    checker_flags -> abstract_env_impl -> __ -> conv_pb -> Sort.t -> Sort.t
    -> bool **)

let cbn_cmp_sort cf x_type x pb s1 s2 =
  (&&)
    ((&&)
      (abstract_env_ext_wf_sortb cf
        (abstract_env_impl_abstract_env_struct cf x_type) x s1)
      (abstract_env_ext_wf_sortb cf
        (abstract_env_impl_abstract_env_struct cf x_type) x s2))
    (abstract_env_compare_sort cf
      (abstract_env_impl_abstract_env_struct cf x_type) x pb s1 s2)

(** val cbn_cmp_level_conv :
    checker_flags -> abstract_env_impl -> __ -> Level.t -> Level.t -> bool **)

let cbn_cmp_level_conv cf x_type x l1 l2 =
  let u1 = Universe.make' l1 in
  let u2 = Universe.make' l2 in
  (&&)
    ((&&)
      (abstract_env_ext_wf_universeb cf
        (abstract_env_impl_abstract_env_struct cf x_type) x u1)
      (abstract_env_ext_wf_universeb cf
        (abstract_env_impl_abstract_env_struct cf x_type) x u2))
    (abstract_env_compare_universe cf
      (abstract_env_impl_abstract_env_struct cf x_type) x Conv u1 u2)

(** val cbn_new_entry :
    checker_flags -> abstract_env_impl -> __ -> term -> Instance.t ->
    cbn_state -> cbn_code * cbn_state **)

let cbn_new_entry cf x_type x t0 u s =
  let ct = cbn_inst_code u t0 in
  let (i, m) =
    cbn_memo_add_entry { cbn_ce_term = t0; cbn_ce_inst = u; cbn_ce_wf =
      (cbn_wf_term_univs cf x_type x ct) } s.cbn_st_memo
  in
  ({ cbn_c_entry = i; cbn_c_path = cbn_path_nil; cbn_c_term = ct },
  (cbn_set_memo m s))

(** val cbn_entry_wf : positive -> cbn_state -> bool **)

let cbn_entry_wf i s =
  match PTree.get i s.cbn_st_memo.cbn_m_codes with
  | Some e -> e.cbn_ce_wf
  | None -> false

(** val cbn_once_body : cbn_code -> cbn_state -> bool * cbn_state **)

let cbn_once_body c s =
  match cbn_get2 c.cbn_c_entry c.cbn_c_path s.cbn_st_memo.cbn_m_once with
  | Some b -> (b, s)
  | None ->
    let b = Nat.leb (cbn_occ O c.cbn_c_term) (S O) in
    (b,
    (cbn_set_memo
      (cbn_memo_set_once
        (cbn_set2 c.cbn_c_entry c.cbn_c_path b s.cbn_st_memo.cbn_m_once)
        s.cbn_st_memo)
      s))

(** val cbn_code_hash : cbn_code -> cbn_state -> coq_N * cbn_state **)

let cbn_code_hash c s =
  match cbn_get2 c.cbn_c_entry c.cbn_c_path s.cbn_st_memo.cbn_m_hash with
  | Some h -> (h, s)
  | None ->
    let h = cbn_thash c.cbn_c_term in
    (h,
    (cbn_set_memo
      (cbn_memo_set_hash
        (cbn_set2 c.cbn_c_entry c.cbn_c_path h s.cbn_st_memo.cbn_m_hash)
        s.cbn_st_memo)
      s))

(** val cbn_ceq_get : cbn_code -> cbn_code -> cbn_state -> bool option **)

let cbn_ceq_get c1 c2 s =
  match cbn_get2 c1.cbn_c_entry c1.cbn_c_path s.cbn_st_memo.cbn_m_ceq with
  | Some m -> cbn_get2 c2.cbn_c_entry c2.cbn_c_path m
  | None -> None

(** val cbn_ceq_set :
    cbn_code -> cbn_code -> bool -> cbn_state -> cbn_state **)

let cbn_ceq_set c1 c2 b s =
  let q = s.cbn_st_memo.cbn_m_ceq in
  let m =
    match cbn_get2 c1.cbn_c_entry c1.cbn_c_path q with
    | Some m -> m
    | None -> PTree.empty
  in
  cbn_set_memo
    (cbn_memo_set_ceq
      (cbn_set2 c1.cbn_c_entry c1.cbn_c_path
        (cbn_set2 c2.cbn_c_entry c2.cbn_c_path b m) q)
      s.cbn_st_memo)
    s

(** val cbn_code_eq :
    checker_flags -> abstract_env_impl -> __ -> cbn_code -> cbn_code ->
    cbn_state -> bool * cbn_state **)

let cbn_code_eq cf x_type x c1 c2 s =
  if cbn_same_id c1 c2
  then (true, s)
  else if negb
            ((&&) (cbn_entry_wf c1.cbn_c_entry s)
              (cbn_entry_wf c2.cbn_c_entry s))
       then (false, s)
       else let (h1, s0) = cbn_code_hash c1 s in
            let (h2, s1) = cbn_code_hash c2 s0 in
            if negb (N.eqb h1 h2)
            then (false, s1)
            else (match cbn_ceq_get c1 c2 s1 with
                  | Some b -> (b, s1)
                  | None ->
                    let b =
                      eqb_term_upto_univ_napp
                        (abstract_env_compare_universe cf
                          (abstract_env_impl_abstract_env_struct cf x_type) x)
                        (abstract_env_compare_sort cf
                          (abstract_env_impl_abstract_env_struct cf x_type) x)
                        (compare_global_instance
                          ((abstract_env_impl_abstract_env_struct cf x_type).abstract_env_lookup
                            x)
                          (abstract_env_compare_universe cf
                            (abstract_env_impl_abstract_env_struct cf x_type)
                            x))
                        Conv O c1.cbn_c_term c2.cbn_c_term
                    in
                    (b, (cbn_ceq_set c1 c2 b s1)))

(** val cbn_alloc :
    cbn_cell -> cbn_root list -> cbn_state -> ((cbn_haddr * cbn_root
    list) * cbn_state) cbn_res **)

let cbn_alloc cl rs s =
  if cbn_gc_due s
  then (match cbn_collect ((CbnRC cl) :: rs) s with
        | CbnCOk x ->
          let (l, s0) = x in
          (match l with
           | [] -> CbnCFail CbnWRoots
           | c :: rs0 ->
             (match c with
              | CbnRC cl0 ->
                let (a, s1) = cbn_alloc_now cl0 s0 in CbnCOk ((a, rs0), s1)
              | _ -> CbnCFail CbnWRoots))
        | CbnCFail w -> CbnCFail w)
  else let (a, s0) = cbn_alloc_now cl s in CbnCOk ((a, rs), s0)

(** val cbn_delta_new :
    checker_flags -> abstract_env_impl -> __ -> kername -> Instance.t -> term
    -> ((Instance.t * positive) * term) list -> cbn_state ->
    cbn_code * cbn_state **)

let cbn_delta_new cf x_type x kn u body insts s =
  let (c, s0) = cbn_new_entry cf x_type x body u s in
  (c,
  (cbn_set_memo
    (cbn_memo_set_delta
      (cbn_dt_add kn (CbnDBody (body, (((u, c.cbn_c_entry),
        c.cbn_c_term) :: insts))) s0.cbn_st_memo.cbn_m_delta)
      s0.cbn_st_memo)
    s0))

(** val cbn_delta :
    checker_flags -> abstract_env_impl -> __ -> kername -> Instance.t ->
    cbn_state -> (cbn_code option * cbn_state) cbn_res **)

let cbn_delta cf x_type x kn u s =
  match cbn_dt_find kn s.cbn_st_memo.cbn_m_delta with
  | Some c ->
    (match c with
     | CbnDAxiom -> Bet2428_probe.machine_stuck kn; CbnCOk (None, s)
     | CbnDBody (body, insts) ->
       (match cbn_find_inst u insts with
        | Some p ->
          let (i, t0) = p in
          CbnCOk ((Some { cbn_c_entry = i; cbn_c_path = cbn_path_nil;
          cbn_c_term = t0 }), s)
        | None ->
          let (c0, s0) = cbn_delta_new cf x_type x kn u body insts s in
          CbnCOk ((Some c0), s0)))
  | None ->
    (match (abstract_env_impl_abstract_env_struct cf x_type).abstract_env_lookup
             x kn with
     | Some g ->
       (match g with
        | PCUICEnvironment.ConstantDecl cb ->
          (match PCUICEnvironment.cst_body cb with
           | Some body ->
             let (c, s0) = cbn_delta_new cf x_type x kn u body [] s in
             CbnCOk ((Some c), s0)
           | None ->
             Bet2428_probe.machine_stuck kn;
             CbnCOk (None,
               (cbn_set_memo
                 (cbn_memo_set_delta
                   (cbn_dt_add kn CbnDAxiom s.cbn_st_memo.cbn_m_delta)
                   s.cbn_st_memo)
                 s)))
        | PCUICEnvironment.InductiveDecl _ -> CbnCFail CbnWDelta)
     | None -> CbnCFail CbnWDelta)

(** val cbn_readback :
    checker_flags -> abstract_env_impl -> __ -> prim_shape -> prim_result ->
    term option **)

let cbn_readback cf x_type x sh r =
  match sh with
  | SInt ->
    (match r with
     | RInt i -> Some (Coq_tPrim (prim_int i))
     | RBool _ -> None)
  | SBool ->
    (match r with
     | RInt _ -> None
     | RBool b ->
       (match (abstract_env_impl_abstract_env_struct cf x_type).abstract_primitive_bool
                x with
        | Some ind -> Some (Coq_tConstruct (ind, (if b then O else S O), []))
        | None -> None))

(** val cbn_prim_step_of :
    checker_flags -> abstract_env_impl -> __ -> kername -> cbn_slot list ->
    cbn_state -> cbn_prim_step **)

let cbn_prim_step_of cf x_type x kn stk s =
  match (abstract_env_impl_abstract_env_struct cf x_type).abstract_prim_op_of
          x kn with
  | Some p ->
    if Nat.leb (arity p) (length stk)
    then (match cbn_slot_lits (firstn (arity p) stk) s with
          | Coq_inl ls ->
            (match prim_op_denote p ls with
             | Some r ->
               (match cbn_readback cf x_type x (info p).po_shape r with
                | Some t0 -> CbnPFire (t0, (skipn (arity p) stk))
                | None -> CbnPStuck)
             | None -> CbnPStuck)
          | Coq_inr p0 -> let (i, x0) = p0 in CbnPForce (i, x0))
    else CbnPStuck
  | None -> CbnPStuck

(** val cbn_gam :
    checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context ->
    nat -> nat -> cbn_root list -> cbn_state -> ((cbn_haddr * cbn_root
    list) * cbn_state) cbn_res **)

let cbn_gam cf x_type x _UU0393_ nctx j rs s =
  let k = cbn_key_of_succ_nat j in
  (match PTree.get k s.cbn_st_gam with
   | Some a -> CbnCOk ((a, rs), s)
   | None ->
     (match nth_error _UU0393_ j with
      | Some decl ->
        (match decl.decl_body with
         | Some b ->
           let (c, s0) = cbn_new_entry cf x_type x b [] s in
           let cl = CbnCSusp ([], O, (S j), c) in
           (match cbn_alloc cl rs s0 with
            | CbnCOk x0 ->
              let (p, s1) = x0 in
              let (a, rs0) = p in
              CbnCOk ((a, rs0),
              (cbn_set_gam (PTree.set k a s1.cbn_st_gam) s1))
            | CbnCFail w -> CbnCFail w)
         | None ->
           let cl = CbnCDone (CbnVNeu ((CbnNVar (sub nctx (S j))), [])) in
           (match cbn_alloc cl rs s with
            | CbnCOk x0 ->
              let (p, s0) = x0 in
              let (a, rs0) = p in
              CbnCOk ((a, rs0),
              (cbn_set_gam (PTree.set k a s0.cbn_st_gam) s0))
            | CbnCFail w -> CbnCFail w))
      | None -> CbnCFail CbnWCtx))

(** val cbn_env_var :
    checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context ->
    nat -> nat -> cbn_env -> cbn_root list -> cbn_state ->
    ((cbn_slot * cbn_root list) * cbn_state) cbn_res **)

let cbn_env_var cf x_type x _UU0393_ nctx n e rs s =
  match nth_error e.cbn_ev_vals n with
  | Some x0 -> CbnCOk ((x0, rs), s)
  | None ->
    (match cbn_gam cf x_type x _UU0393_ nctx
             (add (sub n e.cbn_ev_nvals) e.cbn_ev_goff) rs s with
     | CbnCOk x0 ->
       let (p, s0) = x0 in
       let (a, rs0) = p in CbnCOk (((CbnSAddr a), rs0), s0)
     | CbnCFail w -> CbnCFail w)

(** val cbn_arg_slot :
    checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context ->
    nat -> cbn_env -> cbn_code -> cbn_root list -> cbn_state ->
    ((cbn_slot * cbn_root list) * cbn_state) cbn_res **)

let cbn_arg_slot cf x_type x _UU0393_ nctx e c rs s =
  match c.cbn_c_term with
  | Coq_tRel n -> cbn_env_var cf x_type x _UU0393_ nctx n e rs s
  | _ ->
    CbnCOk (((CbnSInl (e.cbn_ev_vals, e.cbn_ev_nvals, e.cbn_ev_goff, c)),
      rs), s)

(** val cbn_materialize :
    checker_flags -> abstract_env_impl -> __ -> cbn_slot -> cbn_root list ->
    cbn_state -> ((cbn_haddr * cbn_root list) * cbn_state) cbn_res **)

let cbn_materialize cf x_type x x0 rs s =
  match x0 with
  | CbnSAddr a -> CbnCOk ((a, rs), s)
  | CbnSInl (vs, n, o, c) ->
    (match c.cbn_c_term with
     | Coq_tSort _ ->
       cbn_alloc (CbnCDone (CbnVOpen ({ cbn_ev_vals = vs; cbn_ev_nvals = n;
         cbn_ev_goff = o }, c))) rs s
     | Coq_tProd (_, _, _) ->
       cbn_alloc (CbnCDone (CbnVOpen ({ cbn_ev_vals = vs; cbn_ev_nvals = n;
         cbn_ev_goff = o }, c))) rs s
     | Coq_tLambda (_, _, _) ->
       cbn_alloc (CbnCDone (CbnVLam ({ cbn_ev_vals = vs; cbn_ev_nvals = n;
         cbn_ev_goff = o }, c))) rs s
     | Coq_tConst (kn, u) ->
       (match cbn_delta cf x_type x kn u s with
        | CbnCOk x1 ->
          let (o0, s0) = x1 in
          (match o0 with
           | Some _ -> cbn_alloc (CbnCSusp (vs, n, o, c)) rs s0
           | None ->
             cbn_alloc (CbnCDone (CbnVNeu ((CbnNConst c.cbn_c_term), []))) rs
               s0)
        | CbnCFail _ -> cbn_alloc (CbnCSusp (vs, n, o, c)) rs s)
     | Coq_tFix (mfix, idx) ->
       (match nth_error mfix idx with
        | Some _ ->
          cbn_alloc (CbnCDone (CbnVFix ({ cbn_ev_vals = vs; cbn_ev_nvals = n;
            cbn_ev_goff = o }, c, idx, []))) rs s
        | None -> cbn_alloc (CbnCSusp (vs, n, o, c)) rs s)
     | Coq_tPrim _ ->
       cbn_alloc (CbnCDone (CbnVOpen ({ cbn_ev_vals = vs; cbn_ev_nvals = n;
         cbn_ev_goff = o }, c))) rs s
     | _ -> cbn_alloc (CbnCSusp (vs, n, o, c)) rs s)

(** val cbn_slots_has_inl : cbn_slot list -> bool **)

let cbn_slots_has_inl l =
  existsb (fun x ->
    match x with
    | CbnSAddr _ -> false
    | CbnSInl (_, _, _, _) -> true) l

(** val cbn_bind :
    checker_flags -> abstract_env_impl -> __ -> cbn_slot -> cbn_code ->
    cbn_root list -> cbn_state -> ((cbn_slot * cbn_root list) * cbn_state)
    cbn_res **)

let cbn_bind cf x_type x x0 body rs s =
  match x0 with
  | CbnSAddr _ -> CbnCOk ((x0, rs), s)
  | CbnSInl (vals, _, _, _) ->
    let (once, s0) = cbn_once_body body s in
    if (&&) once (negb (cbn_slots_has_inl vals))
    then CbnCOk ((x0, rs), s0)
    else (match cbn_materialize cf x_type x x0 rs s0 with
          | CbnCOk x1 ->
            let (p, s1) = x1 in
            let (a, rs0) = p in CbnCOk (((CbnSAddr a), rs0), s1)
          | CbnCFail w -> CbnCFail w)

(** val cbn_mat_all :
    checker_flags -> abstract_env_impl -> __ -> cbn_fuel -> cbn_slot list ->
    cbn_root list -> cbn_state -> ((cbn_haddr list * cbn_root
    list) * cbn_state) cbn_res **)

let rec cbn_mat_all cf x_type x d l rs s =
  match l with
  | [] -> CbnCOk (([], rs), s)
  | x0 :: l0 ->
    (match d with
     | CbnFO -> CbnCFail CbnWDepth
     | CbnFS k ->
       (match cbn_materialize cf x_type x x0 ((CbnRSk l0) :: rs) s with
        | CbnCOk x1 ->
          let (p, s0) = x1 in
          let (a, rs0) = p in
          (match rs0 with
           | [] -> CbnCFail CbnWRoots
           | c :: rs1 ->
             (match c with
              | CbnRSk l1 ->
                (match cbn_mat_all cf x_type x (k ()) l1 ((CbnRA a) :: rs1) s0 with
                 | CbnCOk x2 ->
                   let (p0, s1) = x2 in
                   let (al, rs2) = p0 in
                   (match rs2 with
                    | [] -> CbnCFail CbnWRoots
                    | c0 :: rs3 ->
                      (match c0 with
                       | CbnRA a0 -> CbnCOk (((a0 :: al), rs3), s1)
                       | _ -> CbnCFail CbnWRoots))
                 | CbnCFail w -> CbnCFail w)
              | _ -> CbnCFail CbnWRoots))
        | CbnCFail w -> CbnCFail w))

(** val cbn_push_fix_cells :
    cbn_env -> cbn_code -> nat -> nat -> cbn_env -> cbn_root list ->
    cbn_state -> ((cbn_env * cbn_root list) * cbn_state) cbn_res **)

let rec cbn_push_fix_cells e c i n acc rs s =
  match n with
  | O -> CbnCOk ((acc, rs), s)
  | S n0 ->
    (match cbn_alloc (CbnCDone (CbnVFix (e, c, i, []))) ((CbnRE e) :: ((CbnRE
             acc) :: rs)) s with
     | CbnCOk x ->
       let (p, s0) = x in
       let (a, rs0) = p in
       (match rs0 with
        | [] -> CbnCFail CbnWRoots
        | c0 :: l ->
          (match c0 with
           | CbnRE e0 ->
             (match l with
              | [] -> CbnCFail CbnWRoots
              | c1 :: rs1 ->
                (match c1 with
                 | CbnRE acc0 ->
                   cbn_push_fix_cells e0 c (S i) n0
                     (cbn_env_push (CbnSAddr a) acc0) rs1 s0
                 | _ -> CbnCFail CbnWRoots))
           | _ -> CbnCFail CbnWRoots))
     | CbnCFail w -> CbnCFail w)

(** val cbn_push_fresh :
    nat -> nat -> cbn_env -> cbn_env -> cbn_root list -> cbn_state ->
    ((((nat * cbn_env) * cbn_env) * cbn_root list) * cbn_state) cbn_res **)

let rec cbn_push_fresh n lvl e1 e2 rs s =
  match n with
  | O -> CbnCOk ((((lvl, e1), e2), rs), s)
  | S n0 ->
    (match cbn_alloc (CbnCDone (CbnVNeu ((CbnNVar lvl), []))) ((CbnRE
             e1) :: ((CbnRE e2) :: rs)) s with
     | CbnCOk x0 ->
       let (p, s0) = x0 in
       let (x, rs0) = p in
       (match rs0 with
        | [] -> CbnCFail CbnWRoots
        | c :: l ->
          (match c with
           | CbnRE e3 ->
             (match l with
              | [] -> CbnCFail CbnWRoots
              | c0 :: rs1 ->
                (match c0 with
                 | CbnRE e4 ->
                   cbn_push_fresh n0 (S lvl) (cbn_env_push (CbnSAddr x) e3)
                     (cbn_env_push (CbnSAddr x) e4) rs1 s0
                 | _ -> CbnCFail CbnWRoots))
           | _ -> CbnCFail CbnWRoots))
     | CbnCFail w -> CbnCFail w)

(** val cbn_eval_slot :
    checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context ->
    nat -> cbn_fuel -> cbn_slot -> cbn_slot list -> cbn_root list ->
    cbn_state -> ((cbn_value * cbn_root list) * cbn_state) cbn_res **)

let cbn_eval_slot cf x_type x _UU0393_ nctx =
  let rec cbn_force d a rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match cbn_heap_get a s with
       | Some c0 ->
         (match c0 with
          | CbnCSusp (vs, n, o, c) ->
            (match cbn_heap_upd a CbnCBusy s with
             | Some s0 ->
               (match cbn_whnf0 d0 { cbn_ev_vals = vs; cbn_ev_nvals = n;
                        cbn_ev_goff = o } c [] ((CbnRA a) :: rs) s0 with
                | CbnCOk x0 ->
                  let (p, s1) = x0 in
                  let (v, rs0) = p in
                  (match rs0 with
                   | [] -> CbnCFail CbnWRoots
                   | c1 :: rs1 ->
                     (match c1 with
                      | CbnRA a0 ->
                        (match cbn_heap_upd a0 (CbnCDone v) s1 with
                         | Some s2 -> CbnCOk ((v, rs1), s2)
                         | None -> CbnCFail CbnWDangling)
                      | _ -> CbnCFail CbnWRoots))
                | CbnCFail w -> CbnCFail w)
             | None -> CbnCFail CbnWDangling)
          | CbnCDone v -> CbnCOk ((v, rs), s)
          | CbnCBusy -> CbnCFail CbnWBusy
          | CbnCFwd _ -> CbnCFail CbnWDangling)
       | None -> CbnCFail CbnWDangling)
  and cbn_eval_slot0 d x0 stk rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match x0 with
       | CbnSAddr a ->
         (match cbn_force d0 a ((CbnRSk stk) :: rs) s with
          | CbnCOk x1 ->
            let (p, s0) = x1 in
            let (v, rs0) = p in
            (match rs0 with
             | [] -> CbnCFail CbnWRoots
             | c :: rs1 ->
               (match c with
                | CbnRSk stk0 -> cbn_apply d0 v stk0 rs1 s0
                | _ -> CbnCFail CbnWRoots))
          | CbnCFail w -> CbnCFail w)
       | CbnSInl (vs, n, o, c) ->
         cbn_whnf0 d0 { cbn_ev_vals = vs; cbn_ev_nvals = n; cbn_ev_goff = o }
           c stk rs s)
  and cbn_whnf0 d e c stk rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match cbn_tick s with
       | Some s0 ->
         (match c.cbn_c_term with
          | Coq_tRel n ->
            (match cbn_env_var cf x_type x _UU0393_ nctx n e ((CbnRSk
                     stk) :: rs) s0 with
             | CbnCOk x0 ->
               let (p, s1) = x0 in
               let (x1, rs0) = p in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c0 :: rs1 ->
                  (match c0 with
                   | CbnRSk stk0 -> cbn_eval_slot0 d0 x1 stk0 rs1 s1
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w)
          | Coq_tVar _ -> CbnCFail CbnWShape
          | Coq_tEvar (_, _) -> CbnCFail CbnWShape
          | Coq_tLambda (_, _, b) ->
            (match stk with
             | [] -> CbnCOk (((CbnVLam (e, c)), rs), s0)
             | x0 :: stk0 ->
               let cb = cbn_child c (Npos BinNums.Coq_xH) b in
               (match cbn_bind cf x_type x x0 cb ((CbnRE e) :: ((CbnRSk
                        stk0) :: rs)) s0 with
                | CbnCOk x1 ->
                  let (p, s1) = x1 in
                  let (x2, rs0) = p in
                  (match rs0 with
                   | [] -> CbnCFail CbnWRoots
                   | c0 :: l ->
                     (match c0 with
                      | CbnRE e0 ->
                        (match l with
                         | [] -> CbnCFail CbnWRoots
                         | c1 :: rs1 ->
                           (match c1 with
                            | CbnRSk stk1 ->
                              cbn_whnf0 d0 (cbn_env_push x2 e0) cb stk1 rs1 s1
                            | _ -> CbnCFail CbnWRoots))
                      | _ -> CbnCFail CbnWRoots))
                | CbnCFail w -> CbnCFail w))
          | Coq_tLetIn (_, b, _, body) ->
            let cb = cbn_child c (Npos (BinNums.Coq_xO BinNums.Coq_xH)) body
            in
            (match cbn_arg_slot cf x_type x _UU0393_ nctx e
                     (cbn_child c N0 b) ((CbnRE e) :: ((CbnRSk stk) :: rs)) s0 with
             | CbnCOk x0 ->
               let (p, s1) = x0 in
               let (x1, rs0) = p in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c0 :: l ->
                  (match c0 with
                   | CbnRE e0 ->
                     (match l with
                      | [] -> CbnCFail CbnWRoots
                      | c1 :: rs1 ->
                        (match c1 with
                         | CbnRSk stk0 ->
                           (match cbn_bind cf x_type x x1 cb ((CbnRE
                                    e0) :: ((CbnRSk stk0) :: rs1)) s1 with
                            | CbnCOk x2 ->
                              let (p0, s2) = x2 in
                              let (x3, rs2) = p0 in
                              (match rs2 with
                               | [] -> CbnCFail CbnWRoots
                               | c2 :: l0 ->
                                 (match c2 with
                                  | CbnRE e1 ->
                                    (match l0 with
                                     | [] -> CbnCFail CbnWRoots
                                     | c3 :: rs3 ->
                                       (match c3 with
                                        | CbnRSk stk1 ->
                                          cbn_whnf0 d0 (cbn_env_push x3 e1)
                                            cb stk1 rs3 s2
                                        | _ -> CbnCFail CbnWRoots))
                                  | _ -> CbnCFail CbnWRoots))
                            | CbnCFail w -> CbnCFail w)
                         | _ -> CbnCFail CbnWRoots))
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w)
          | Coq_tApp (f, arg) ->
            (match cbn_arg_slot cf x_type x _UU0393_ nctx e
                     (cbn_child c (Npos BinNums.Coq_xH) arg) ((CbnRE
                     e) :: ((CbnRSk stk) :: rs)) s0 with
             | CbnCOk x0 ->
               let (p, s1) = x0 in
               let (x1, rs0) = p in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c0 :: l ->
                  (match c0 with
                   | CbnRE e0 ->
                     (match l with
                      | [] -> CbnCFail CbnWRoots
                      | c1 :: rs1 ->
                        (match c1 with
                         | CbnRSk stk0 ->
                           cbn_whnf0 d0 e0 (cbn_child c N0 f) (x1 :: stk0)
                             rs1 s1
                         | _ -> CbnCFail CbnWRoots))
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w)
          | Coq_tConst (kn, u) ->
            (match cbn_delta cf x_type x kn u s0 with
             | CbnCOk x0 ->
               let (r, s1) = x0 in
               (match r with
                | Some c' -> cbn_whnf0 d0 cbn_env_empty c' stk rs s1
                | None ->
                  (match cbn_prim_step_of cf x_type x kn stk s1 with
                   | CbnPStuck ->
                     (match cbn_mat_all cf x_type x d0 stk rs s1 with
                      | CbnCOk x1 ->
                        let (p, s2) = x1 in
                        let (sp, rs0) = p in
                        CbnCOk (((CbnVNeu ((CbnNConst c.cbn_c_term), sp)),
                        rs0), s2)
                      | CbnCFail w -> CbnCFail w)
                   | CbnPFire (t0, rest) ->
                     let (c', s2) = cbn_new_entry cf x_type x t0 [] s1 in
                     cbn_whnf0 d0 cbn_env_empty c' rest rs s2
                   | CbnPForce (i, x1) ->
                     (match cbn_materialize cf x_type x x1 ((CbnRSk
                              stk) :: rs) s1 with
                      | CbnCOk x2 ->
                        let (p, s2) = x2 in
                        let (a, rs0) = p in
                        (match rs0 with
                         | [] -> CbnCFail CbnWRoots
                         | c0 :: rs1 ->
                           (match c0 with
                            | CbnRSk stk0 ->
                              let stk1 = cbn_list_set stk0 i (CbnSAddr a) in
                              (match cbn_force d0 a ((CbnRSk stk1) :: rs1) s2 with
                               | CbnCOk x3 ->
                                 let (p0, s3) = x3 in
                                 let (v, rs2) = p0 in
                                 (match rs2 with
                                  | [] -> CbnCFail CbnWRoots
                                  | c1 :: rs3 ->
                                    (match c1 with
                                     | CbnRSk stk2 ->
                                       if cbn_value_is_lit v
                                       then cbn_whnf0 d0 cbn_env_empty c stk2
                                              rs3 s3
                                       else (match cbn_mat_all cf x_type x d0
                                                     stk2 rs3 s3 with
                                             | CbnCOk x4 ->
                                               let (p1, s4) = x4 in
                                               let (sp, rs4) = p1 in
                                               CbnCOk (((CbnVNeu ((CbnNConst
                                               c.cbn_c_term), sp)), rs4), s4)
                                             | CbnCFail w -> CbnCFail w)
                                     | _ -> CbnCFail CbnWRoots))
                               | CbnCFail w -> CbnCFail w)
                            | _ -> CbnCFail CbnWRoots))
                      | CbnCFail w -> CbnCFail w)))
             | CbnCFail w -> CbnCFail w)
          | Coq_tInd (_, _) ->
            (match cbn_mat_all cf x_type x d0 stk rs s0 with
             | CbnCOk x0 ->
               let (p, s1) = x0 in
               let (sp, rs0) = p in
               CbnCOk (((CbnVCon (c.cbn_c_term, sp)), rs0), s1)
             | CbnCFail w -> CbnCFail w)
          | Coq_tConstruct (_, _, _) ->
            (match cbn_mat_all cf x_type x d0 stk rs s0 with
             | CbnCOk x0 ->
               let (p, s1) = x0 in
               let (sp, rs0) = p in
               CbnCOk (((CbnVCon (c.cbn_c_term, sp)), rs0), s1)
             | CbnCFail w -> CbnCFail w)
          | Coq_tCase (ci, _, scrut, brs) ->
            (match cbn_whnf0 d0 e (cbn_child c N0 scrut) [] ((CbnRE
                     e) :: ((CbnRSk stk) :: rs)) s0 with
             | CbnCOk x0 ->
               let (p0, s1) = x0 in
               let (v, rs0) = p0 in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c0 :: l ->
                  (match c0 with
                   | CbnRE e0 ->
                     (match l with
                      | [] -> CbnCFail CbnWRoots
                      | c1 :: rs1 ->
                        (match c1 with
                         | CbnRSk stk0 ->
                           (match v with
                            | CbnVCon (h, args) ->
                              (match h with
                               | Coq_tConstruct (ind, n, _) ->
                                 if cbn_inductive_eqb ind ci.ci_ind
                                 then (match nth_error brs n with
                                       | Some br ->
                                         let cargs = skipn ci.ci_npar args in
                                         if (&&)
                                              (forallb cbn_is_assum
                                                br.bcontext)
                                              (reflect_nat (length args)
                                                (add ci.ci_npar
                                                  (PCUICEnvironment.context_assumptions
                                                    br.bcontext)))
                                         then cbn_whnf0 d0
                                                (cbn_env_push_addrs cargs e0)
                                                (cbn_child c
                                                  (cbn_case_branch_step
                                                    (N.of_nat n))
                                                  br.bbody)
                                                stk0 rs1 s1
                                         else CbnCFail CbnWShape
                                       | None -> CbnCFail CbnWShape)
                                 else CbnCFail CbnWShape
                               | _ -> CbnCFail CbnWShape)
                            | CbnVLam (_, _) -> CbnCFail CbnWShape
                            | CbnVFix (_, _, _, _) -> CbnCFail CbnWShape
                            | CbnVOpen (_, _) -> CbnCFail CbnWShape
                            | _ ->
                              (match cbn_mat_all cf x_type x d0 stk0 ((CbnRE
                                       e0) :: rs1) s1 with
                               | CbnCOk x1 ->
                                 let (p1, s2) = x1 in
                                 let (sp, rs2) = p1 in
                                 (match rs2 with
                                  | [] -> CbnCFail CbnWRoots
                                  | c2 :: rs3 ->
                                    (match c2 with
                                     | CbnRE e1 ->
                                       CbnCOk (((CbnVStuck (e1, c, sp)),
                                         rs3), s2)
                                     | _ -> CbnCFail CbnWRoots))
                               | CbnCFail w -> CbnCFail w))
                         | _ -> CbnCFail CbnWRoots))
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w)
          | Coq_tProj (p, arg) ->
            (match cbn_whnf0 d0 e (cbn_child c N0 arg) [] ((CbnRE
                     e) :: ((CbnRSk stk) :: rs)) s0 with
             | CbnCOk x0 ->
               let (p0, s1) = x0 in
               let (v, rs0) = p0 in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c0 :: l ->
                  (match c0 with
                   | CbnRE e0 ->
                     (match l with
                      | [] -> CbnCFail CbnWRoots
                      | c1 :: rs1 ->
                        (match c1 with
                         | CbnRSk stk0 ->
                           (match v with
                            | CbnVCon (h, args) ->
                              (match h with
                               | Coq_tConstruct (ind, n, _) ->
                                 (match n with
                                  | O ->
                                    if cbn_inductive_eqb ind p.proj_ind
                                    then (match nth_error args
                                                  (add p.proj_npars
                                                    p.proj_arg) with
                                          | Some a ->
                                            cbn_eval_slot0 d0 (CbnSAddr a)
                                              stk0 rs1 s1
                                          | None -> CbnCFail CbnWShape)
                                    else CbnCFail CbnWShape
                                  | S _ -> CbnCFail CbnWShape)
                               | _ -> CbnCFail CbnWShape)
                            | CbnVLam (_, _) -> CbnCFail CbnWShape
                            | CbnVFix (_, _, _, _) -> CbnCFail CbnWShape
                            | CbnVOpen (_, _) -> CbnCFail CbnWShape
                            | _ ->
                              (match cbn_mat_all cf x_type x d0 stk0 ((CbnRE
                                       e0) :: rs1) s1 with
                               | CbnCOk x1 ->
                                 let (p1, s2) = x1 in
                                 let (sp, rs2) = p1 in
                                 (match rs2 with
                                  | [] -> CbnCFail CbnWRoots
                                  | c2 :: rs3 ->
                                    (match c2 with
                                     | CbnRE e1 ->
                                       CbnCOk (((CbnVStuck (e1, c, sp)),
                                         rs3), s2)
                                     | _ -> CbnCFail CbnWRoots))
                               | CbnCFail w -> CbnCFail w))
                         | _ -> CbnCFail CbnWRoots))
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w)
          | Coq_tFix (mfix, idx) -> cbn_whnf_fix d0 e c mfix idx stk rs s0
          | Coq_tCoFix (_, _) -> CbnCFail CbnWShape
          | _ ->
            (match stk with
             | [] -> CbnCOk (((CbnVOpen (e, c)), rs), s0)
             | _ :: _ -> CbnCFail CbnWShape))
       | None -> CbnCFail CbnWSteps)
  and cbn_whnf_fix d e c mfix idx stk rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match nth_error mfix idx with
       | Some def ->
         (match nth_error stk def.rarg with
          | Some x0 ->
            (match cbn_materialize cf x_type x x0 ((CbnRE e) :: ((CbnRSk
                     stk) :: rs)) s with
             | CbnCOk x1 ->
               let (p, s0) = x1 in
               let (a, rs0) = p in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c0 :: l ->
                  (match c0 with
                   | CbnRE e0 ->
                     (match l with
                      | [] -> CbnCFail CbnWRoots
                      | c1 :: rs1 ->
                        (match c1 with
                         | CbnRSk stk0 ->
                           let stk1 = cbn_list_set stk0 def.rarg (CbnSAddr a)
                           in
                           (match cbn_force d0 a ((CbnRE e0) :: ((CbnRSk
                                    stk1) :: rs1)) s0 with
                            | CbnCOk x2 ->
                              let (p0, s1) = x2 in
                              let (v, rs2) = p0 in
                              (match rs2 with
                               | [] -> CbnCFail CbnWRoots
                               | c2 :: l0 ->
                                 (match c2 with
                                  | CbnRE e1 ->
                                    (match l0 with
                                     | [] -> CbnCFail CbnWRoots
                                     | c3 :: rs3 ->
                                       (match c3 with
                                        | CbnRSk stk2 ->
                                          (match v with
                                           | CbnVCon (h, _) ->
                                             (match h with
                                              | Coq_tConstruct (_, _, _) ->
                                                (match cbn_alloc (CbnCDone v)
                                                         ((CbnRE
                                                         e1) :: ((CbnRSk
                                                         stk2) :: rs3)) s1 with
                                                 | CbnCOk x3 ->
                                                   let (p1, s2) = x3 in
                                                   let (a2, rs4) = p1 in
                                                   (match rs4 with
                                                    | [] -> CbnCFail CbnWRoots
                                                    | c4 :: l1 ->
                                                      (match c4 with
                                                       | CbnRE e2 ->
                                                         (match l1 with
                                                          | [] ->
                                                            CbnCFail CbnWRoots
                                                          | c5 :: rs5 ->
                                                            (match c5 with
                                                             | CbnRSk stk3 ->
                                                               let stk4 =
                                                                 cbn_list_set
                                                                   stk3
                                                                   def.rarg
                                                                   (CbnSAddr
                                                                   a2)
                                                               in
                                                               (match 
                                                                cbn_push_fix_cells
                                                                  e2 c O
                                                                  (length
                                                                    mfix)
                                                                  e2 ((CbnRSk
                                                                  stk4) :: rs5)
                                                                  s2 with
                                                                | CbnCOk x4 ->
                                                                  let (
                                                                    p2, s3) =
                                                                    x4
                                                                  in
                                                                  let (
                                                                    e', rs6) =
                                                                    p2
                                                                  in
                                                                  (match rs6 with
                                                                   | [] ->
                                                                    CbnCFail
                                                                    CbnWRoots
                                                                   | c6 :: rs7 ->
                                                                    (match c6 with
                                                                    | CbnRSk stk5 ->
                                                                    cbn_whnf0
                                                                    d0 e'
                                                                    (cbn_child
                                                                    c
                                                                    (N.of_nat
                                                                    idx)
                                                                    def.dbody)
                                                                    stk5 rs7
                                                                    s3
                                                                    | _ ->
                                                                    CbnCFail
                                                                    CbnWRoots))
                                                                | CbnCFail w ->
                                                                  CbnCFail w)
                                                             | _ ->
                                                               CbnCFail
                                                                 CbnWRoots))
                                                       | _ ->
                                                         CbnCFail CbnWRoots))
                                                 | CbnCFail w -> CbnCFail w)
                                              | _ -> CbnCFail CbnWShape)
                                           | CbnVLam (_, _) ->
                                             CbnCFail CbnWShape
                                           | CbnVFix (_, _, _, _) ->
                                             CbnCFail CbnWShape
                                           | CbnVOpen (_, _) ->
                                             CbnCFail CbnWShape
                                           | _ ->
                                             (match cbn_mat_all cf x_type x
                                                      d0 stk2 ((CbnRE
                                                      e1) :: rs3) s1 with
                                              | CbnCOk x3 ->
                                                let (p1, s2) = x3 in
                                                let (sp, rs4) = p1 in
                                                (match rs4 with
                                                 | [] -> CbnCFail CbnWRoots
                                                 | c4 :: rs5 ->
                                                   (match c4 with
                                                    | CbnRE e2 ->
                                                      CbnCOk (((CbnVStuckFix
                                                        (e2, c, idx, sp)),
                                                        rs5), s2)
                                                    | _ -> CbnCFail CbnWRoots))
                                              | CbnCFail w -> CbnCFail w))
                                        | _ -> CbnCFail CbnWRoots))
                                  | _ -> CbnCFail CbnWRoots))
                            | CbnCFail w -> CbnCFail w)
                         | _ -> CbnCFail CbnWRoots))
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w)
          | None ->
            (match cbn_mat_all cf x_type x d0 stk ((CbnRE e) :: rs) s with
             | CbnCOk x0 ->
               let (p, s0) = x0 in
               let (sp, rs0) = p in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c0 :: rs1 ->
                  (match c0 with
                   | CbnRE e0 ->
                     CbnCOk (((CbnVFix (e0, c, idx, sp)), rs1), s0)
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w))
       | None -> CbnCFail CbnWShape)
  and cbn_apply d v stk rs s =
    match stk with
    | [] -> CbnCOk ((v, rs), s)
    | _ :: _ ->
      (match d with
       | CbnFO -> CbnCFail CbnWDepth
       | CbnFS k ->
         let d0 = k () in
         (match v with
          | CbnVLam (e, c) ->
            (match c.cbn_c_term with
             | Coq_tLambda (_, _, b) ->
               (match stk with
                | [] -> CbnCFail CbnWShape
                | x0 :: stk0 ->
                  let cb = cbn_child c (Npos BinNums.Coq_xH) b in
                  (match cbn_bind cf x_type x x0 cb ((CbnRE e) :: ((CbnRSk
                           stk0) :: rs)) s with
                   | CbnCOk x1 ->
                     let (p, s0) = x1 in
                     let (x2, rs0) = p in
                     (match rs0 with
                      | [] -> CbnCFail CbnWRoots
                      | c0 :: l ->
                        (match c0 with
                         | CbnRE e0 ->
                           (match l with
                            | [] -> CbnCFail CbnWRoots
                            | c1 :: rs1 ->
                              (match c1 with
                               | CbnRSk stk1 ->
                                 cbn_whnf0 d0 (cbn_env_push x2 e0) cb stk1
                                   rs1 s0
                               | _ -> CbnCFail CbnWRoots))
                         | _ -> CbnCFail CbnWRoots))
                   | CbnCFail w -> CbnCFail w))
             | _ -> CbnCFail CbnWShape)
          | CbnVFix (e, c, idx, args) ->
            (match c.cbn_c_term with
             | Coq_tFix (mfix, _) ->
               cbn_whnf_fix d0 e c mfix idx
                 (app (map (fun x0 -> CbnSAddr x0) args) stk) rs s
             | _ -> CbnCFail CbnWShape)
          | CbnVOpen (_, _) -> CbnCFail CbnWShape
          | _ ->
            (match cbn_mat_all cf x_type x d0 stk ((CbnRV v) :: rs) s with
             | CbnCOk x0 ->
               let (p, s0) = x0 in
               let (sp, rs0) = p in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c :: rs1 ->
                  (match c with
                   | CbnRV v0 ->
                     (match cbn_add_spine v0 sp with
                      | Some v1 -> CbnCOk ((v1, rs1), s0)
                      | None -> CbnCFail CbnWShape)
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w)))
  in cbn_eval_slot0

(** val cbn_whnf :
    checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context ->
    nat -> cbn_fuel -> cbn_env -> cbn_code -> cbn_slot list -> cbn_root list
    -> cbn_state -> ((cbn_value * cbn_root list) * cbn_state) cbn_res **)

let cbn_whnf cf x_type x _UU0393_ nctx =
  let rec cbn_force d a rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match cbn_heap_get a s with
       | Some c0 ->
         (match c0 with
          | CbnCSusp (vs, n, o, c) ->
            (match cbn_heap_upd a CbnCBusy s with
             | Some s0 ->
               (match cbn_whnf0 d0 { cbn_ev_vals = vs; cbn_ev_nvals = n;
                        cbn_ev_goff = o } c [] ((CbnRA a) :: rs) s0 with
                | CbnCOk x0 ->
                  let (p, s1) = x0 in
                  let (v, rs0) = p in
                  (match rs0 with
                   | [] -> CbnCFail CbnWRoots
                   | c1 :: rs1 ->
                     (match c1 with
                      | CbnRA a0 ->
                        (match cbn_heap_upd a0 (CbnCDone v) s1 with
                         | Some s2 -> CbnCOk ((v, rs1), s2)
                         | None -> CbnCFail CbnWDangling)
                      | _ -> CbnCFail CbnWRoots))
                | CbnCFail w -> CbnCFail w)
             | None -> CbnCFail CbnWDangling)
          | CbnCDone v -> CbnCOk ((v, rs), s)
          | CbnCBusy -> CbnCFail CbnWBusy
          | CbnCFwd _ -> CbnCFail CbnWDangling)
       | None -> CbnCFail CbnWDangling)
  and cbn_eval_slot0 d x0 stk rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match x0 with
       | CbnSAddr a ->
         (match cbn_force d0 a ((CbnRSk stk) :: rs) s with
          | CbnCOk x1 ->
            let (p, s0) = x1 in
            let (v, rs0) = p in
            (match rs0 with
             | [] -> CbnCFail CbnWRoots
             | c :: rs1 ->
               (match c with
                | CbnRA _ -> CbnCFail CbnWRoots
                | CbnRSl _ -> CbnCFail CbnWRoots
                | CbnRE _ -> CbnCFail CbnWRoots
                | CbnRV _ -> CbnCFail CbnWRoots
                | CbnRSk stk0 -> cbn_apply d0 v stk0 rs1 s0
                | CbnRSp _ -> CbnCFail CbnWRoots
                | CbnRC _ -> CbnCFail CbnWRoots))
          | CbnCFail w -> CbnCFail w)
       | CbnSInl (vs, n, o, c) ->
         cbn_whnf0 d0 { cbn_ev_vals = vs; cbn_ev_nvals = n; cbn_ev_goff = o }
           c stk rs s)
  and cbn_whnf0 d e c stk rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match cbn_tick s with
       | Some s0 ->
         (match c.cbn_c_term with
          | Coq_tRel n ->
            (match cbn_env_var cf x_type x _UU0393_ nctx n e ((CbnRSk
                     stk) :: rs) s0 with
             | CbnCOk x0 ->
               let (p, s1) = x0 in
               let (x1, rs0) = p in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c0 :: rs1 ->
                  (match c0 with
                   | CbnRSk stk0 -> cbn_eval_slot0 d0 x1 stk0 rs1 s1
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w)
          | Coq_tVar _ -> CbnCFail CbnWShape
          | Coq_tEvar (_, _) -> CbnCFail CbnWShape
          | Coq_tLambda (_, _, b) ->
            (match stk with
             | [] -> CbnCOk (((CbnVLam (e, c)), rs), s0)
             | x0 :: stk0 ->
               let cb = cbn_child c (Npos BinNums.Coq_xH) b in
               (match cbn_bind cf x_type x x0 cb ((CbnRE e) :: ((CbnRSk
                        stk0) :: rs)) s0 with
                | CbnCOk x1 ->
                  let (p, s1) = x1 in
                  let (x2, rs0) = p in
                  (match rs0 with
                   | [] -> CbnCFail CbnWRoots
                   | c0 :: l ->
                     (match c0 with
                      | CbnRE e0 ->
                        (match l with
                         | [] -> CbnCFail CbnWRoots
                         | c1 :: rs1 ->
                           (match c1 with
                            | CbnRSk stk1 ->
                              cbn_whnf0 d0 (cbn_env_push x2 e0) cb stk1 rs1 s1
                            | _ -> CbnCFail CbnWRoots))
                      | _ -> CbnCFail CbnWRoots))
                | CbnCFail w -> CbnCFail w))
          | Coq_tLetIn (_, b, _, body) ->
            let cb = cbn_child c (Npos (BinNums.Coq_xO BinNums.Coq_xH)) body
            in
            (match cbn_arg_slot cf x_type x _UU0393_ nctx e
                     (cbn_child c N0 b) ((CbnRE e) :: ((CbnRSk stk) :: rs)) s0 with
             | CbnCOk x0 ->
               let (p, s1) = x0 in
               let (x1, rs0) = p in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c0 :: l ->
                  (match c0 with
                   | CbnRE e0 ->
                     (match l with
                      | [] -> CbnCFail CbnWRoots
                      | c1 :: rs1 ->
                        (match c1 with
                         | CbnRSk stk0 ->
                           (match cbn_bind cf x_type x x1 cb ((CbnRE
                                    e0) :: ((CbnRSk stk0) :: rs1)) s1 with
                            | CbnCOk x2 ->
                              let (p0, s2) = x2 in
                              let (x3, rs2) = p0 in
                              (match rs2 with
                               | [] -> CbnCFail CbnWRoots
                               | c2 :: l0 ->
                                 (match c2 with
                                  | CbnRE e1 ->
                                    (match l0 with
                                     | [] -> CbnCFail CbnWRoots
                                     | c3 :: rs3 ->
                                       (match c3 with
                                        | CbnRSk stk1 ->
                                          cbn_whnf0 d0 (cbn_env_push x3 e1)
                                            cb stk1 rs3 s2
                                        | _ -> CbnCFail CbnWRoots))
                                  | _ -> CbnCFail CbnWRoots))
                            | CbnCFail w -> CbnCFail w)
                         | _ -> CbnCFail CbnWRoots))
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w)
          | Coq_tApp (f, arg) ->
            (match cbn_arg_slot cf x_type x _UU0393_ nctx e
                     (cbn_child c (Npos BinNums.Coq_xH) arg) ((CbnRE
                     e) :: ((CbnRSk stk) :: rs)) s0 with
             | CbnCOk x0 ->
               let (p, s1) = x0 in
               let (x1, rs0) = p in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c0 :: l ->
                  (match c0 with
                   | CbnRE e0 ->
                     (match l with
                      | [] -> CbnCFail CbnWRoots
                      | c1 :: rs1 ->
                        (match c1 with
                         | CbnRSk stk0 ->
                           cbn_whnf0 d0 e0 (cbn_child c N0 f) (x1 :: stk0)
                             rs1 s1
                         | _ -> CbnCFail CbnWRoots))
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w)
          | Coq_tConst (kn, u) ->
            (match cbn_delta cf x_type x kn u s0 with
             | CbnCOk x0 ->
               let (r, s1) = x0 in
               (match r with
                | Some c' -> cbn_whnf0 d0 cbn_env_empty c' stk rs s1
                | None ->
                  (match cbn_prim_step_of cf x_type x kn stk s1 with
                   | CbnPStuck ->
                     (match cbn_mat_all cf x_type x d0 stk rs s1 with
                      | CbnCOk x1 ->
                        let (p, s2) = x1 in
                        let (sp, rs0) = p in
                        CbnCOk (((CbnVNeu ((CbnNConst c.cbn_c_term), sp)),
                        rs0), s2)
                      | CbnCFail w -> CbnCFail w)
                   | CbnPFire (t0, rest) ->
                     let (c', s2) = cbn_new_entry cf x_type x t0 [] s1 in
                     cbn_whnf0 d0 cbn_env_empty c' rest rs s2
                   | CbnPForce (i, x1) ->
                     (match cbn_materialize cf x_type x x1 ((CbnRSk
                              stk) :: rs) s1 with
                      | CbnCOk x2 ->
                        let (p, s2) = x2 in
                        let (a, rs0) = p in
                        (match rs0 with
                         | [] -> CbnCFail CbnWRoots
                         | c0 :: rs1 ->
                           (match c0 with
                            | CbnRSk stk0 ->
                              let stk1 = cbn_list_set stk0 i (CbnSAddr a) in
                              (match cbn_force d0 a ((CbnRSk stk1) :: rs1) s2 with
                               | CbnCOk x3 ->
                                 let (p0, s3) = x3 in
                                 let (v, rs2) = p0 in
                                 (match rs2 with
                                  | [] -> CbnCFail CbnWRoots
                                  | c1 :: rs3 ->
                                    (match c1 with
                                     | CbnRSk stk2 ->
                                       if cbn_value_is_lit v
                                       then cbn_whnf0 d0 cbn_env_empty c stk2
                                              rs3 s3
                                       else (match cbn_mat_all cf x_type x d0
                                                     stk2 rs3 s3 with
                                             | CbnCOk x4 ->
                                               let (p1, s4) = x4 in
                                               let (sp, rs4) = p1 in
                                               CbnCOk (((CbnVNeu ((CbnNConst
                                               c.cbn_c_term), sp)), rs4), s4)
                                             | CbnCFail w -> CbnCFail w)
                                     | _ -> CbnCFail CbnWRoots))
                               | CbnCFail w -> CbnCFail w)
                            | _ -> CbnCFail CbnWRoots))
                      | CbnCFail w -> CbnCFail w)))
             | CbnCFail w -> CbnCFail w)
          | Coq_tInd (_, _) ->
            (match cbn_mat_all cf x_type x d0 stk rs s0 with
             | CbnCOk x0 ->
               let (p, s1) = x0 in
               let (sp, rs0) = p in
               CbnCOk (((CbnVCon (c.cbn_c_term, sp)), rs0), s1)
             | CbnCFail w -> CbnCFail w)
          | Coq_tConstruct (_, _, _) ->
            (match cbn_mat_all cf x_type x d0 stk rs s0 with
             | CbnCOk x0 ->
               let (p, s1) = x0 in
               let (sp, rs0) = p in
               CbnCOk (((CbnVCon (c.cbn_c_term, sp)), rs0), s1)
             | CbnCFail w -> CbnCFail w)
          | Coq_tCase (ci, _, scrut, brs) ->
            (match cbn_whnf0 d0 e (cbn_child c N0 scrut) [] ((CbnRE
                     e) :: ((CbnRSk stk) :: rs)) s0 with
             | CbnCOk x0 ->
               let (p0, s1) = x0 in
               let (v, rs0) = p0 in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c0 :: l ->
                  (match c0 with
                   | CbnRE e0 ->
                     (match l with
                      | [] -> CbnCFail CbnWRoots
                      | c1 :: rs1 ->
                        (match c1 with
                         | CbnRSk stk0 ->
                           (match v with
                            | CbnVCon (h, args) ->
                              (match h with
                               | Coq_tConstruct (ind, n, _) ->
                                 if cbn_inductive_eqb ind ci.ci_ind
                                 then (match nth_error brs n with
                                       | Some br ->
                                         let cargs = skipn ci.ci_npar args in
                                         if (&&)
                                              (forallb cbn_is_assum
                                                br.bcontext)
                                              (reflect_nat (length args)
                                                (add ci.ci_npar
                                                  (PCUICEnvironment.context_assumptions
                                                    br.bcontext)))
                                         then cbn_whnf0 d0
                                                (cbn_env_push_addrs cargs e0)
                                                (cbn_child c
                                                  (cbn_case_branch_step
                                                    (N.of_nat n))
                                                  br.bbody)
                                                stk0 rs1 s1
                                         else CbnCFail CbnWShape
                                       | None -> CbnCFail CbnWShape)
                                 else CbnCFail CbnWShape
                               | _ -> CbnCFail CbnWShape)
                            | CbnVLam (_, _) -> CbnCFail CbnWShape
                            | CbnVFix (_, _, _, _) -> CbnCFail CbnWShape
                            | CbnVOpen (_, _) -> CbnCFail CbnWShape
                            | _ ->
                              (match cbn_mat_all cf x_type x d0 stk0 ((CbnRE
                                       e0) :: rs1) s1 with
                               | CbnCOk x1 ->
                                 let (p1, s2) = x1 in
                                 let (sp, rs2) = p1 in
                                 (match rs2 with
                                  | [] -> CbnCFail CbnWRoots
                                  | c2 :: rs3 ->
                                    (match c2 with
                                     | CbnRE e1 ->
                                       CbnCOk (((CbnVStuck (e1, c, sp)),
                                         rs3), s2)
                                     | _ -> CbnCFail CbnWRoots))
                               | CbnCFail w -> CbnCFail w))
                         | _ -> CbnCFail CbnWRoots))
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w)
          | Coq_tProj (p, arg) ->
            (match cbn_whnf0 d0 e (cbn_child c N0 arg) [] ((CbnRE
                     e) :: ((CbnRSk stk) :: rs)) s0 with
             | CbnCOk x0 ->
               let (p0, s1) = x0 in
               let (v, rs0) = p0 in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c0 :: l ->
                  (match c0 with
                   | CbnRE e0 ->
                     (match l with
                      | [] -> CbnCFail CbnWRoots
                      | c1 :: rs1 ->
                        (match c1 with
                         | CbnRSk stk0 ->
                           (match v with
                            | CbnVCon (h, args) ->
                              (match h with
                               | Coq_tConstruct (ind, n, _) ->
                                 (match n with
                                  | O ->
                                    if cbn_inductive_eqb ind p.proj_ind
                                    then (match nth_error args
                                                  (add p.proj_npars
                                                    p.proj_arg) with
                                          | Some a ->
                                            cbn_eval_slot0 d0 (CbnSAddr a)
                                              stk0 rs1 s1
                                          | None -> CbnCFail CbnWShape)
                                    else CbnCFail CbnWShape
                                  | S _ -> CbnCFail CbnWShape)
                               | _ -> CbnCFail CbnWShape)
                            | CbnVLam (_, _) -> CbnCFail CbnWShape
                            | CbnVFix (_, _, _, _) -> CbnCFail CbnWShape
                            | CbnVOpen (_, _) -> CbnCFail CbnWShape
                            | _ ->
                              (match cbn_mat_all cf x_type x d0 stk0 ((CbnRE
                                       e0) :: rs1) s1 with
                               | CbnCOk x1 ->
                                 let (p1, s2) = x1 in
                                 let (sp, rs2) = p1 in
                                 (match rs2 with
                                  | [] -> CbnCFail CbnWRoots
                                  | c2 :: rs3 ->
                                    (match c2 with
                                     | CbnRE e1 ->
                                       CbnCOk (((CbnVStuck (e1, c, sp)),
                                         rs3), s2)
                                     | _ -> CbnCFail CbnWRoots))
                               | CbnCFail w -> CbnCFail w))
                         | _ -> CbnCFail CbnWRoots))
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w)
          | Coq_tFix (mfix, idx) -> cbn_whnf_fix d0 e c mfix idx stk rs s0
          | Coq_tCoFix (_, _) -> CbnCFail CbnWShape
          | _ ->
            (match stk with
             | [] -> CbnCOk (((CbnVOpen (e, c)), rs), s0)
             | _ :: _ -> CbnCFail CbnWShape))
       | None -> CbnCFail CbnWSteps)
  and cbn_whnf_fix d e c mfix idx stk rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match nth_error mfix idx with
       | Some def ->
         (match nth_error stk def.rarg with
          | Some x0 ->
            (match cbn_materialize cf x_type x x0 ((CbnRE e) :: ((CbnRSk
                     stk) :: rs)) s with
             | CbnCOk x1 ->
               let (p, s0) = x1 in
               let (a, rs0) = p in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c0 :: l ->
                  (match c0 with
                   | CbnRE e0 ->
                     (match l with
                      | [] -> CbnCFail CbnWRoots
                      | c1 :: rs1 ->
                        (match c1 with
                         | CbnRSk stk0 ->
                           let stk1 = cbn_list_set stk0 def.rarg (CbnSAddr a)
                           in
                           (match cbn_force d0 a ((CbnRE e0) :: ((CbnRSk
                                    stk1) :: rs1)) s0 with
                            | CbnCOk x2 ->
                              let (p0, s1) = x2 in
                              let (v, rs2) = p0 in
                              (match rs2 with
                               | [] -> CbnCFail CbnWRoots
                               | c2 :: l0 ->
                                 (match c2 with
                                  | CbnRE e1 ->
                                    (match l0 with
                                     | [] -> CbnCFail CbnWRoots
                                     | c3 :: rs3 ->
                                       (match c3 with
                                        | CbnRSk stk2 ->
                                          (match v with
                                           | CbnVCon (h, _) ->
                                             (match h with
                                              | Coq_tConstruct (_, _, _) ->
                                                (match cbn_alloc (CbnCDone v)
                                                         ((CbnRE
                                                         e1) :: ((CbnRSk
                                                         stk2) :: rs3)) s1 with
                                                 | CbnCOk x3 ->
                                                   let (p1, s2) = x3 in
                                                   let (a2, rs4) = p1 in
                                                   (match rs4 with
                                                    | [] -> CbnCFail CbnWRoots
                                                    | c4 :: l1 ->
                                                      (match c4 with
                                                       | CbnRE e2 ->
                                                         (match l1 with
                                                          | [] ->
                                                            CbnCFail CbnWRoots
                                                          | c5 :: rs5 ->
                                                            (match c5 with
                                                             | CbnRSk stk3 ->
                                                               let stk4 =
                                                                 cbn_list_set
                                                                   stk3
                                                                   def.rarg
                                                                   (CbnSAddr
                                                                   a2)
                                                               in
                                                               (match 
                                                                cbn_push_fix_cells
                                                                  e2 c O
                                                                  (length
                                                                    mfix)
                                                                  e2 ((CbnRSk
                                                                  stk4) :: rs5)
                                                                  s2 with
                                                                | CbnCOk x4 ->
                                                                  let (
                                                                    p2, s3) =
                                                                    x4
                                                                  in
                                                                  let (
                                                                    e', rs6) =
                                                                    p2
                                                                  in
                                                                  (match rs6 with
                                                                   | [] ->
                                                                    CbnCFail
                                                                    CbnWRoots
                                                                   | c6 :: rs7 ->
                                                                    (match c6 with
                                                                    | CbnRSk stk5 ->
                                                                    cbn_whnf0
                                                                    d0 e'
                                                                    (cbn_child
                                                                    c
                                                                    (N.of_nat
                                                                    idx)
                                                                    def.dbody)
                                                                    stk5 rs7
                                                                    s3
                                                                    | _ ->
                                                                    CbnCFail
                                                                    CbnWRoots))
                                                                | CbnCFail w ->
                                                                  CbnCFail w)
                                                             | _ ->
                                                               CbnCFail
                                                                 CbnWRoots))
                                                       | _ ->
                                                         CbnCFail CbnWRoots))
                                                 | CbnCFail w -> CbnCFail w)
                                              | _ -> CbnCFail CbnWShape)
                                           | CbnVLam (_, _) ->
                                             CbnCFail CbnWShape
                                           | CbnVFix (_, _, _, _) ->
                                             CbnCFail CbnWShape
                                           | CbnVOpen (_, _) ->
                                             CbnCFail CbnWShape
                                           | _ ->
                                             (match cbn_mat_all cf x_type x
                                                      d0 stk2 ((CbnRE
                                                      e1) :: rs3) s1 with
                                              | CbnCOk x3 ->
                                                let (p1, s2) = x3 in
                                                let (sp, rs4) = p1 in
                                                (match rs4 with
                                                 | [] -> CbnCFail CbnWRoots
                                                 | c4 :: rs5 ->
                                                   (match c4 with
                                                    | CbnRE e2 ->
                                                      CbnCOk (((CbnVStuckFix
                                                        (e2, c, idx, sp)),
                                                        rs5), s2)
                                                    | _ -> CbnCFail CbnWRoots))
                                              | CbnCFail w -> CbnCFail w))
                                        | _ -> CbnCFail CbnWRoots))
                                  | _ -> CbnCFail CbnWRoots))
                            | CbnCFail w -> CbnCFail w)
                         | _ -> CbnCFail CbnWRoots))
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w)
          | None ->
            (match cbn_mat_all cf x_type x d0 stk ((CbnRE e) :: rs) s with
             | CbnCOk x0 ->
               let (p, s0) = x0 in
               let (sp, rs0) = p in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c0 :: rs1 ->
                  (match c0 with
                   | CbnRE e0 ->
                     CbnCOk (((CbnVFix (e0, c, idx, sp)), rs1), s0)
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w))
       | None -> CbnCFail CbnWShape)
  and cbn_apply d v stk rs s =
    match stk with
    | [] -> CbnCOk ((v, rs), s)
    | _ :: _ ->
      (match d with
       | CbnFO -> CbnCFail CbnWDepth
       | CbnFS k ->
         let d0 = k () in
         (match v with
          | CbnVLam (e, c) ->
            (match c.cbn_c_term with
             | Coq_tLambda (_, _, b) ->
               (match stk with
                | [] -> CbnCFail CbnWShape
                | x0 :: stk0 ->
                  let cb = cbn_child c (Npos BinNums.Coq_xH) b in
                  (match cbn_bind cf x_type x x0 cb ((CbnRE e) :: ((CbnRSk
                           stk0) :: rs)) s with
                   | CbnCOk x1 ->
                     let (p, s0) = x1 in
                     let (x2, rs0) = p in
                     (match rs0 with
                      | [] -> CbnCFail CbnWRoots
                      | c0 :: l ->
                        (match c0 with
                         | CbnRE e0 ->
                           (match l with
                            | [] -> CbnCFail CbnWRoots
                            | c1 :: rs1 ->
                              (match c1 with
                               | CbnRSk stk1 ->
                                 cbn_whnf0 d0 (cbn_env_push x2 e0) cb stk1
                                   rs1 s0
                               | _ -> CbnCFail CbnWRoots))
                         | _ -> CbnCFail CbnWRoots))
                   | CbnCFail w -> CbnCFail w))
             | _ -> CbnCFail CbnWShape)
          | CbnVFix (e, c, idx, args) ->
            (match c.cbn_c_term with
             | Coq_tFix (mfix, _) ->
               cbn_whnf_fix d0 e c mfix idx
                 (app (map (fun x0 -> CbnSAddr x0) args) stk) rs s
             | _ -> CbnCFail CbnWShape)
          | CbnVOpen (_, _) -> CbnCFail CbnWShape
          | _ ->
            (match cbn_mat_all cf x_type x d0 stk ((CbnRV v) :: rs) s with
             | CbnCOk x0 ->
               let (p, s0) = x0 in
               let (sp, rs0) = p in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c :: rs1 ->
                  (match c with
                   | CbnRV v0 ->
                     (match cbn_add_spine v0 sp with
                      | Some v1 -> CbnCOk ((v1, rs1), s0)
                      | None -> CbnCFail CbnWShape)
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w)))
  in cbn_whnf0

(** val cbn_map_st :
    ('a1 -> 'a3 -> ('a2 * 'a3) cbn_res) -> 'a1 list -> 'a3 -> ('a2
    list * 'a3) cbn_res **)

let rec cbn_map_st f l s =
  match l with
  | [] -> CbnCOk ([], s)
  | x :: l0 ->
    (match f x s with
     | CbnCOk x0 ->
       let (y, s0) = x0 in
       (match cbn_map_st f l0 s0 with
        | CbnCOk x1 -> let (ys, s1) = x1 in CbnCOk ((y :: ys), s1)
        | CbnCFail w -> CbnCFail w)
     | CbnCFail w -> CbnCFail w)

(** val cbn_rb_susp :
    nat -> cbn_fuel -> nat -> cbn_env -> term -> cbn_state ->
    (term * cbn_state) cbn_res **)

let cbn_rb_susp nctx =
  let rec cbn_rb_cell d lvl a s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match cbn_heap_get a s with
       | Some c0 ->
         (match c0 with
          | CbnCSusp (vs, n, o, c) ->
            cbn_rb_susp0 d0 lvl { cbn_ev_vals = vs; cbn_ev_nvals = n;
              cbn_ev_goff = o } c.cbn_c_term s
          | CbnCDone v -> cbn_rb_value d0 lvl v s
          | CbnCBusy -> CbnCFail CbnWBusy
          | CbnCFwd _ -> CbnCFail CbnWDangling)
       | None -> CbnCFail CbnWDangling)
  and cbn_rb_slot d lvl x s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match x with
       | CbnSAddr a -> cbn_rb_cell d0 lvl a s
       | CbnSInl (vs, n, o, c) ->
         cbn_rb_susp0 d0 lvl { cbn_ev_vals = vs; cbn_ev_nvals = n;
           cbn_ev_goff = o } c.cbn_c_term s)
  and cbn_rb_susp0 d lvl e t0 s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match cbn_tick s with
       | Some s0 ->
         (match cbn_map_st (cbn_rb_slot d0 lvl) e.cbn_ev_vals s0 with
          | CbnCOk x ->
            let (ts, s1) = x in
            CbnCOk
            ((subst ts O
               (lift (add (sub lvl nctx) e.cbn_ev_goff) e.cbn_ev_nvals t0)),
            s1)
          | CbnCFail w -> CbnCFail w)
       | None -> CbnCFail CbnWSteps)
  and cbn_rb_value d lvl v s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      let spine = fun h sp s0 ->
        match cbn_map_st (cbn_rb_cell d0 lvl) sp s0 with
        | CbnCOk x -> let (ts, s1) = x in CbnCOk ((mkApps h ts), s1)
        | CbnCFail w -> CbnCFail w
      in
      (match v with
       | CbnVCon (h, sp) -> spine h sp s
       | CbnVLam (e, c) -> cbn_rb_susp0 d0 lvl e c.cbn_c_term s
       | CbnVFix (e, c, i, sp) ->
         (match c.cbn_c_term with
          | Coq_tFix (mfix, _) ->
            (match cbn_rb_susp0 d0 lvl e (Coq_tFix (mfix, i)) s with
             | CbnCOk x -> let (h, s0) = x in spine h sp s0
             | CbnCFail w -> CbnCFail w)
          | _ -> CbnCFail CbnWShape)
       | CbnVStuckFix (e, c, i, sp) ->
         (match c.cbn_c_term with
          | Coq_tFix (mfix, _) ->
            (match cbn_rb_susp0 d0 lvl e (Coq_tFix (mfix, i)) s with
             | CbnCOk x -> let (h, s0) = x in spine h sp s0
             | CbnCFail w -> CbnCFail w)
          | _ -> CbnCFail CbnWShape)
       | CbnVNeu (h0, sp) ->
         (match h0 with
          | CbnNVar l -> spine (Coq_tRel (sub lvl (S l))) sp s
          | CbnNConst h -> spine h sp s)
       | CbnVOpen (e, c) -> cbn_rb_susp0 d0 lvl e c.cbn_c_term s
       | CbnVStuck (e, c, sp) ->
         (match cbn_rb_susp0 d0 lvl e c.cbn_c_term s with
          | CbnCOk x -> let (h, s0) = x in spine h sp s0
          | CbnCFail w -> CbnCFail w))
  in cbn_rb_susp0

(** val cbn_slot_same : cbn_slot -> cbn_slot -> bool **)

let cbn_slot_same x1 x2 =
  match x1 with
  | CbnSAddr a1 ->
    (match x2 with
     | CbnSAddr a2 -> cbn_haddr_eqb a1 a2
     | CbnSInl (_, _, _, _) -> false)
  | CbnSInl (_, _, _, _) -> false

(** val cbn_susp_same : cbn_haddr -> cbn_haddr -> cbn_state -> bool **)

let cbn_susp_same a1 a2 s =
  match cbn_heap_get a1 s with
  | Some c ->
    (match c with
     | CbnCSusp (vs1, n1, o1, c1) ->
       (match cbn_heap_get a2 s with
        | Some c0 ->
          (match c0 with
           | CbnCSusp (vs2, n2, o2, c2) ->
             (&&)
               ((&&) ((&&) (Nat.eqb n1 n2) (Nat.eqb o1 o2))
                 (cbn_same_id c1 c2))
               (forallb2 cbn_slot_same vs1 vs2)
           | _ -> false)
        | None -> false)
     | _ -> false)
  | None -> false

(** val cbn_conv_term :
    checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context ->
    nat -> cbn_fuel -> nat -> conv_pb -> cbn_env -> cbn_code -> cbn_env ->
    cbn_code -> cbn_root list -> cbn_state -> ((bool * cbn_root
    list) * cbn_state) cbn_res **)

let cbn_conv_term cf x_type x _UU0393_ nctx =
  let rec cbn_conv_slot d lvl le x1 x2 rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match x1 with
       | CbnSAddr a1 ->
         (match x2 with
          | CbnSAddr a2 ->
            if cbn_haddr_eqb a1 a2
            then CbnCOk ((true, rs), s)
            else if cbn_susp_same a1 a2 s
                 then CbnCOk ((true, rs), s)
                 else cbn_conv_eval d0 lvl le x1 x2 rs s
          | CbnSInl (_, _, _, _) -> cbn_conv_eval d0 lvl le x1 x2 rs s)
       | CbnSInl (vs1, n1, o1, c1) ->
         (match x2 with
          | CbnSAddr _ -> cbn_conv_eval d0 lvl le x1 x2 rs s
          | CbnSInl (vs2, n2, o2, c2) ->
            (match cbn_conv_same_code d0 lvl { cbn_ev_vals = vs1;
                     cbn_ev_nvals = n1; cbn_ev_goff = o1 } c1 { cbn_ev_vals =
                     vs2; cbn_ev_nvals = n2; cbn_ev_goff = o2 } c2 ((CbnRSl
                     x1) :: ((CbnRSl x2) :: rs)) s with
             | CbnCOk x0 ->
               let (p, s0) = x0 in
               let (b, rs0) = p in
               (match rs0 with
                | [] -> CbnCFail CbnWRoots
                | c :: l ->
                  (match c with
                   | CbnRSl x3 ->
                     (match l with
                      | [] -> CbnCFail CbnWRoots
                      | c0 :: rs1 ->
                        (match c0 with
                         | CbnRSl x4 ->
                           if b
                           then CbnCOk ((true, rs1), s0)
                           else cbn_conv_eval d0 lvl le x3 x4 rs1 s0
                         | _ -> CbnCFail CbnWRoots))
                   | _ -> CbnCFail CbnWRoots))
             | CbnCFail w -> CbnCFail w)))
  and cbn_conv_eval d lvl le x1 x2 rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match cbn_eval_slot cf x_type x _UU0393_ nctx d0 x1 [] ((CbnRSl
               x2) :: rs) s with
       | CbnCOk x0 ->
         let (p, s0) = x0 in
         let (v1, rs0) = p in
         (match rs0 with
          | [] -> CbnCFail CbnWRoots
          | c :: rs1 ->
            (match c with
             | CbnRSl x3 ->
               (match cbn_eval_slot cf x_type x _UU0393_ nctx d0 x3 []
                        ((CbnRV v1) :: rs1) s0 with
                | CbnCOk x4 ->
                  let (p0, s1) = x4 in
                  let (v2, rs2) = p0 in
                  (match rs2 with
                   | [] -> CbnCFail CbnWRoots
                   | c0 :: rs3 ->
                     (match c0 with
                      | CbnRV v3 -> cbn_conv_value d0 lvl le v3 v2 rs3 s1
                      | _ -> CbnCFail CbnWRoots))
                | CbnCFail w -> CbnCFail w)
             | _ -> CbnCFail CbnWRoots))
       | CbnCFail w -> CbnCFail w)
  and cbn_conv_cells d lvl l1 l2 rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match l1 with
       | [] ->
         (match l2 with
          | [] -> CbnCOk ((true, rs), s)
          | _ :: _ -> CbnCOk ((false, rs), s))
       | a1 :: l3 ->
         (match l2 with
          | [] -> CbnCOk ((false, rs), s)
          | a2 :: l4 ->
            (match cbn_conv_slot d0 lvl Conv (CbnSAddr a1) (CbnSAddr a2)
                     ((CbnRSp l3) :: ((CbnRSp l4) :: rs)) s with
             | CbnCOk x0 ->
               let (p, s0) = x0 in
               let (b, rs0) = p in
               if b
               then (match rs0 with
                     | [] -> CbnCFail CbnWRoots
                     | c :: l ->
                       (match c with
                        | CbnRSp l5 ->
                          (match l with
                           | [] -> CbnCFail CbnWRoots
                           | c0 :: rs1 ->
                             (match c0 with
                              | CbnRSp l6 ->
                                cbn_conv_cells d0 lvl l5 l6 rs1 s0
                              | _ -> CbnCFail CbnWRoots))
                        | _ -> CbnCFail CbnWRoots))
               else CbnCOk ((false, (skipn (S (S O)) rs0)), s0)
             | CbnCFail w -> CbnCFail w)))
  and cbn_conv_term0 d lvl le e1 c1 e2 c2 rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match cbn_whnf cf x_type x _UU0393_ nctx d0 e1 c1 [] ((CbnRE
               e2) :: rs) s with
       | CbnCOk x0 ->
         let (p, s0) = x0 in
         let (v1, rs0) = p in
         (match rs0 with
          | [] -> CbnCFail CbnWRoots
          | c :: rs1 ->
            (match c with
             | CbnRE e3 ->
               (match cbn_whnf cf x_type x _UU0393_ nctx d0 e3 c2 [] ((CbnRV
                        v1) :: rs1) s0 with
                | CbnCOk x1 ->
                  let (p0, s1) = x1 in
                  let (v2, rs2) = p0 in
                  (match rs2 with
                   | [] -> CbnCFail CbnWRoots
                   | c0 :: rs3 ->
                     (match c0 with
                      | CbnRV v3 -> cbn_conv_value d0 lvl le v3 v2 rs3 s1
                      | _ -> CbnCFail CbnWRoots))
                | CbnCFail w -> CbnCFail w)
             | _ -> CbnCFail CbnWRoots))
       | CbnCFail w -> CbnCFail w)
  and cbn_conv_same_code d lvl e1 c1 e2 c2 rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      if (&&) (reflect_nat e1.cbn_ev_goff e2.cbn_ev_goff)
           (reflect_nat e1.cbn_ev_nvals e2.cbn_ev_nvals)
      then let (b, s0) = cbn_code_eq cf x_type x c1 c2 s in
           if b
           then cbn_same_code_cells d0 lvl c1.cbn_c_term O e1.cbn_ev_vals
                  e2.cbn_ev_vals rs s0
           else CbnCOk ((false, rs), s0)
      else CbnCOk ((false, rs), s)
  and cbn_same_code_cells d lvl t0 i l1 l2 rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match l1 with
       | [] ->
         (match l2 with
          | [] -> CbnCOk ((true, rs), s)
          | _ :: _ -> CbnCOk ((false, rs), s))
       | x1 :: l3 ->
         (match l2 with
          | [] -> CbnCOk ((false, rs), s)
          | x2 :: l4 ->
            if (||) (cbn_slot_same x1 x2) (noccur_between i (S O) t0)
            then cbn_same_code_cells d0 lvl t0 (S i) l3 l4 rs s
            else (match cbn_conv_slot d0 lvl Conv x1 x2 ((CbnRSk
                          l3) :: ((CbnRSk l4) :: rs)) s with
                  | CbnCOk x0 ->
                    let (p, s0) = x0 in
                    let (b, rs0) = p in
                    if b
                    then (match rs0 with
                          | [] -> CbnCFail CbnWRoots
                          | c :: l ->
                            (match c with
                             | CbnRSk l5 ->
                               (match l with
                                | [] -> CbnCFail CbnWRoots
                                | c0 :: rs1 ->
                                  (match c0 with
                                   | CbnRSk l6 ->
                                     cbn_same_code_cells d0 lvl t0 (S i) l5
                                       l6 rs1 s0
                                   | _ -> CbnCFail CbnWRoots))
                             | _ -> CbnCFail CbnWRoots))
                    else CbnCOk ((false, (skipn (S (S O)) rs0)), s0)
                  | CbnCFail w -> CbnCFail w)))
  and cbn_case_cong d lvl e1 c1 e2 c2 rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match c1.cbn_c_term with
       | Coq_tRel _ -> CbnCOk ((false, rs), s)
       | Coq_tVar _ -> CbnCOk ((false, rs), s)
       | Coq_tEvar (_, _) -> CbnCOk ((false, rs), s)
       | Coq_tSort _ -> CbnCOk ((false, rs), s)
       | Coq_tProd (_, _, _) -> CbnCOk ((false, rs), s)
       | Coq_tLambda (_, _, _) -> CbnCOk ((false, rs), s)
       | Coq_tLetIn (_, _, _, _) -> CbnCOk ((false, rs), s)
       | Coq_tApp (_, _) -> CbnCOk ((false, rs), s)
       | Coq_tConst (_, _) -> CbnCOk ((false, rs), s)
       | Coq_tInd (_, _) -> CbnCOk ((false, rs), s)
       | Coq_tConstruct (_, _, _) -> CbnCOk ((false, rs), s)
       | Coq_tCase (ci1, p1, sc1, brs1) ->
         (match c2.cbn_c_term with
          | Coq_tRel _ -> CbnCOk ((false, rs), s)
          | Coq_tVar _ -> CbnCOk ((false, rs), s)
          | Coq_tEvar (_, _) -> CbnCOk ((false, rs), s)
          | Coq_tSort _ -> CbnCOk ((false, rs), s)
          | Coq_tProd (_, _, _) -> CbnCOk ((false, rs), s)
          | Coq_tLambda (_, _, _) -> CbnCOk ((false, rs), s)
          | Coq_tLetIn (_, _, _, _) -> CbnCOk ((false, rs), s)
          | Coq_tApp (_, _) -> CbnCOk ((false, rs), s)
          | Coq_tConst (_, _) -> CbnCOk ((false, rs), s)
          | Coq_tInd (_, _) -> CbnCOk ((false, rs), s)
          | Coq_tConstruct (_, _, _) -> CbnCOk ((false, rs), s)
          | Coq_tCase (ci2, p2, sc2, brs2) ->
            if (&&)
                 ((&&)
                   ((&&)
                     ((&&) (cbn_case_info_eqb ci1 ci2)
                       (reflect_nat (length brs1) (length brs2)))
                     (reflect_nat (length p1.pparams) (length p2.pparams)))
                   (forallb2 (cbn_cmp_level_conv cf x_type x) p1.puinst
                     p2.puinst))
                 (cbn_case_ctx_ok p1.pcontext p2.pcontext)
            then (match cbn_case_params d0 lvl e1 c1 e2 c2 N0 p1.pparams
                          p2.pparams ((CbnRE e1) :: ((CbnRE e2) :: rs)) s with
                  | CbnCOk x0 ->
                    let (p, s0) = x0 in
                    let (b, rs0) = p in
                    if b
                    then (match rs0 with
                          | [] -> CbnCFail CbnWRoots
                          | c :: l ->
                            (match c with
                             | CbnRA _ -> CbnCFail CbnWRoots
                             | CbnRSl _ -> CbnCFail CbnWRoots
                             | CbnRE e3 ->
                               (match l with
                                | [] -> CbnCFail CbnWRoots
                                | c0 :: rs1 ->
                                  (match c0 with
                                   | CbnRA _ -> CbnCFail CbnWRoots
                                   | CbnRSl _ -> CbnCFail CbnWRoots
                                   | CbnRE e4 ->
                                     (match cbn_push_fresh
                                              (length p1.pcontext) lvl e3 e4
                                              ((CbnRE e3) :: ((CbnRE
                                              e4) :: rs1)) s0 with
                                      | CbnCOk x1 ->
                                        let (p0, s1) = x1 in
                                        let (r, rs2) = p0 in
                                        let (p3, er2) = r in
                                        let (lvlr, er1) = p3 in
                                        (match cbn_conv_term0 d0 lvlr Conv
                                                 er1
                                                 (cbn_child c1 (Npos
                                                   BinNums.Coq_xH) p1.preturn)
                                                 er2
                                                 (cbn_child c2 (Npos
                                                   BinNums.Coq_xH) p2.preturn)
                                                 rs2 s1 with
                                         | CbnCOk x2 ->
                                           let (p4, s2) = x2 in
                                           let (b0, rs3) = p4 in
                                           if b0
                                           then (match rs3 with
                                                 | [] -> CbnCFail CbnWRoots
                                                 | c3 :: l0 ->
                                                   (match c3 with
                                                    | CbnRA _ ->
                                                      CbnCFail CbnWRoots
                                                    | CbnRSl _ ->
                                                      CbnCFail CbnWRoots
                                                    | CbnRE e5 ->
                                                      (match l0 with
                                                       | [] ->
                                                         CbnCFail CbnWRoots
                                                       | c4 :: rs4 ->
                                                         (match c4 with
                                                          | CbnRA _ ->
                                                            CbnCFail CbnWRoots
                                                          | CbnRSl _ ->
                                                            CbnCFail CbnWRoots
                                                          | CbnRE e6 ->
                                                            (match cbn_conv_term0
                                                                    d0 lvl
                                                                    Conv e5
                                                                    (cbn_child
                                                                    c1 N0 sc1)
                                                                    e6
                                                                    (cbn_child
                                                                    c2 N0 sc2)
                                                                    ((CbnRE
                                                                    e5) :: ((CbnRE
                                                                    e6) :: rs4))
                                                                    s2 with
                                                             | CbnCOk x3 ->
                                                               let (p5, s3) =
                                                                 x3
                                                               in
                                                               let (b1, rs5) =
                                                                 p5
                                                               in
                                                               if b1
                                                               then (match rs5 with
                                                                    | [] ->
                                                                    CbnCFail
                                                                    CbnWRoots
                                                                    | c5 :: l1 ->
                                                                    (match c5 with
                                                                    | CbnRE e7 ->
                                                                    (match l1 with
                                                                    | [] ->
                                                                    CbnCFail
                                                                    CbnWRoots
                                                                    | c6 :: rs6 ->
                                                                    (match c6 with
                                                                    | CbnRE e8 ->
                                                                    cbn_case_branches
                                                                    d0 lvl e7
                                                                    c1 e8 c2
                                                                    N0 brs1
                                                                    brs2 rs6
                                                                    s3
                                                                    | _ ->
                                                                    CbnCFail
                                                                    CbnWRoots))
                                                                    | _ ->
                                                                    CbnCFail
                                                                    CbnWRoots))
                                                               else CbnCOk
                                                                    ((false,
                                                                    (skipn (S
                                                                    (S O))
                                                                    rs5)), s3)
                                                             | CbnCFail w ->
                                                               CbnCFail w)
                                                          | _ ->
                                                            CbnCFail CbnWRoots))
                                                    | _ -> CbnCFail CbnWRoots))
                                           else CbnCOk ((false,
                                                  (skipn (S (S O)) rs3)), s2)
                                         | CbnCFail w -> CbnCFail w)
                                      | CbnCFail w -> CbnCFail w)
                                   | _ -> CbnCFail CbnWRoots))
                             | _ -> CbnCFail CbnWRoots))
                    else CbnCOk ((false, (skipn (S (S O)) rs0)), s0)
                  | CbnCFail w -> CbnCFail w)
            else CbnCOk ((false, rs), s)
          | _ -> CbnCOk ((false, rs), s))
       | _ -> CbnCOk ((false, rs), s))
  and cbn_case_params d lvl e1 c1 e2 c2 i l1 l2 rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match l1 with
       | [] ->
         (match l2 with
          | [] -> CbnCOk ((true, rs), s)
          | _ :: _ -> CbnCOk ((false, rs), s))
       | t1 :: l3 ->
         (match l2 with
          | [] -> CbnCOk ((false, rs), s)
          | t2 :: l4 ->
            (match cbn_conv_term0 d0 lvl Conv e1
                     (cbn_child c1 (cbn_case_param_step i) t1) e2
                     (cbn_child c2 (cbn_case_param_step i) t2) ((CbnRE
                     e1) :: ((CbnRE e2) :: rs)) s with
             | CbnCOk x0 ->
               let (p, s0) = x0 in
               let (b, rs0) = p in
               if b
               then (match rs0 with
                     | [] -> CbnCFail CbnWRoots
                     | c :: l ->
                       (match c with
                        | CbnRE e3 ->
                          (match l with
                           | [] -> CbnCFail CbnWRoots
                           | c0 :: rs1 ->
                             (match c0 with
                              | CbnRE e4 ->
                                cbn_case_params d0 lvl e3 c1 e4 c2 (N.succ i)
                                  l3 l4 rs1 s0
                              | _ -> CbnCFail CbnWRoots))
                        | _ -> CbnCFail CbnWRoots))
               else CbnCOk ((false, (skipn (S (S O)) rs0)), s0)
             | CbnCFail w -> CbnCFail w)))
  and cbn_case_branches d lvl e1 c1 e2 c2 i l1 l2 rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match l1 with
       | [] ->
         (match l2 with
          | [] -> CbnCOk ((true, rs), s)
          | _ :: _ -> CbnCOk ((false, rs), s))
       | b1 :: l3 ->
         (match l2 with
          | [] -> CbnCOk ((false, rs), s)
          | b2 :: l4 ->
            if cbn_case_ctx_ok b1.bcontext b2.bcontext
            then (match cbn_push_fresh (length b1.bcontext) lvl e1 e2 ((CbnRE
                          e1) :: ((CbnRE e2) :: rs)) s with
                  | CbnCOk x0 ->
                    let (p, s0) = x0 in
                    let (r, rs0) = p in
                    let (p0, eb2) = r in
                    let (lvlb, eb1) = p0 in
                    (match cbn_conv_term0 d0 lvlb Conv eb1
                             (cbn_child c1 (cbn_case_branch_step i) b1.bbody)
                             eb2
                             (cbn_child c2 (cbn_case_branch_step i) b2.bbody)
                             rs0 s0 with
                     | CbnCOk x1 ->
                       let (p1, s1) = x1 in
                       let (b, rs1) = p1 in
                       if b
                       then (match rs1 with
                             | [] -> CbnCFail CbnWRoots
                             | c :: l ->
                               (match c with
                                | CbnRE e3 ->
                                  (match l with
                                   | [] -> CbnCFail CbnWRoots
                                   | c0 :: rs2 ->
                                     (match c0 with
                                      | CbnRE e4 ->
                                        cbn_case_branches d0 lvl e3 c1 e4 c2
                                          (N.succ i) l3 l4 rs2 s1
                                      | _ -> CbnCFail CbnWRoots))
                                | _ -> CbnCFail CbnWRoots))
                       else CbnCOk ((false, (skipn (S (S O)) rs1)), s1)
                     | CbnCFail w -> CbnCFail w)
                  | CbnCFail w -> CbnCFail w)
            else CbnCOk ((false, rs), s)))
  and cbn_conv_rows d lvl le v1 v2 rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match v1 with
       | CbnVCon (h1, sp1) ->
         (match v2 with
          | CbnVCon (h2, sp2) ->
            let n = length sp1 in
            if (&&) (reflect_nat n (length sp2))
                 (cbn_cmp_term cf x_type x le n h1 h2)
            then cbn_conv_cells d0 lvl sp1 sp2 rs s
            else CbnCOk ((false, rs), s)
          | _ -> CbnCOk ((false, rs), s))
       | CbnVLam (e1, c1) ->
         (match v2 with
          | CbnVLam (e2, c2) ->
            (match c1.cbn_c_term with
             | Coq_tLambda (na1, a1, b1) ->
               (match c2.cbn_c_term with
                | Coq_tLambda (na2, a2, b2) ->
                  if eqb_binder_annot na1 na2
                  then (match cbn_conv_term0 d0 lvl Conv e1
                                (cbn_child c1 N0 a1) e2 (cbn_child c2 N0 a2)
                                ((CbnRE e1) :: ((CbnRE e2) :: rs)) s with
                        | CbnCOk x0 ->
                          let (p, s0) = x0 in
                          let (b, rs0) = p in
                          if b
                          then (match rs0 with
                                | [] -> CbnCFail CbnWRoots
                                | c :: l ->
                                  (match c with
                                   | CbnRE e3 ->
                                     (match l with
                                      | [] -> CbnCFail CbnWRoots
                                      | c0 :: rs1 ->
                                        (match c0 with
                                         | CbnRE e4 ->
                                           (match cbn_alloc (CbnCDone
                                                    (CbnVNeu ((CbnNVar lvl),
                                                    []))) ((CbnRE
                                                    e3) :: ((CbnRE
                                                    e4) :: rs1)) s0 with
                                            | CbnCOk x1 ->
                                              let (p0, s1) = x1 in
                                              let (x2, rs2) = p0 in
                                              (match rs2 with
                                               | [] -> CbnCFail CbnWRoots
                                               | c3 :: l0 ->
                                                 (match c3 with
                                                  | CbnRE e5 ->
                                                    (match l0 with
                                                     | [] ->
                                                       CbnCFail CbnWRoots
                                                     | c4 :: rs3 ->
                                                       (match c4 with
                                                        | CbnRE e6 ->
                                                          cbn_conv_term0 d0
                                                            (S lvl) Conv
                                                            (cbn_env_push
                                                              (CbnSAddr x2)
                                                              e5)
                                                            (cbn_child c1
                                                              (Npos
                                                              BinNums.Coq_xH)
                                                              b1)
                                                            (cbn_env_push
                                                              (CbnSAddr x2)
                                                              e6)
                                                            (cbn_child c2
                                                              (Npos
                                                              BinNums.Coq_xH)
                                                              b2)
                                                            rs3 s1
                                                        | _ ->
                                                          CbnCFail CbnWRoots))
                                                  | _ -> CbnCFail CbnWRoots))
                                            | CbnCFail w -> CbnCFail w)
                                         | _ -> CbnCFail CbnWRoots))
                                   | _ -> CbnCFail CbnWRoots))
                          else CbnCOk ((false, (skipn (S (S O)) rs0)), s0)
                        | CbnCFail w -> CbnCFail w)
                  else CbnCOk ((false, rs), s)
                | _ -> CbnCOk ((false, rs), s))
             | _ -> CbnCOk ((false, rs), s))
          | _ -> CbnCOk ((false, rs), s))
       | CbnVFix (e1, c1, i1, sp1) ->
         (match v2 with
          | CbnVFix (e2, c2, i2, sp2) ->
            if (&&) (reflect_nat i1 i2)
                 (reflect_nat (length sp1) (length sp2))
            then (match c1.cbn_c_term with
                  | Coq_tFix (m1, _) ->
                    (match c2.cbn_c_term with
                     | Coq_tFix (m2, _) ->
                       (match cbn_rb_susp nctx d0 lvl e1 (Coq_tFix (m1, i1)) s with
                        | CbnCOk x0 ->
                          let (t1, s0) = x0 in
                          (match cbn_rb_susp nctx d0 lvl e2 (Coq_tFix (m2,
                                   i2)) s0 with
                           | CbnCOk x1 ->
                             let (t2, s1) = x1 in
                             if cbn_cmp_term cf x_type x Conv (length sp1) t1
                                  t2
                             then cbn_conv_cells d0 lvl sp1 sp2 rs s1
                             else CbnCOk ((false, rs), s1)
                           | CbnCFail w -> CbnCFail w)
                        | CbnCFail w -> CbnCFail w)
                     | _ -> CbnCOk ((false, rs), s))
                  | _ -> CbnCOk ((false, rs), s))
            else CbnCOk ((false, rs), s)
          | _ -> CbnCOk ((false, rs), s))
       | CbnVStuckFix (e1, c1, i1, sp1) ->
         (match v2 with
          | CbnVStuckFix (e2, c2, i2, sp2) ->
            if (&&) (reflect_nat i1 i2)
                 (reflect_nat (length sp1) (length sp2))
            then (match c1.cbn_c_term with
                  | Coq_tFix (m1, _) ->
                    (match c2.cbn_c_term with
                     | Coq_tFix (m2, _) ->
                       (match cbn_rb_susp nctx d0 lvl e1 (Coq_tFix (m1, i1)) s with
                        | CbnCOk x0 ->
                          let (t1, s0) = x0 in
                          (match cbn_rb_susp nctx d0 lvl e2 (Coq_tFix (m2,
                                   i2)) s0 with
                           | CbnCOk x1 ->
                             let (t2, s1) = x1 in
                             if cbn_cmp_term cf x_type x Conv (length sp1) t1
                                  t2
                             then cbn_conv_cells d0 lvl sp1 sp2 rs s1
                             else CbnCOk ((false, rs), s1)
                           | CbnCFail w -> CbnCFail w)
                        | CbnCFail w -> CbnCFail w)
                     | _ -> CbnCOk ((false, rs), s))
                  | _ -> CbnCOk ((false, rs), s))
            else CbnCOk ((false, rs), s)
          | _ -> CbnCOk ((false, rs), s))
       | CbnVNeu (h, sp1) ->
         (match h with
          | CbnNVar l1 ->
            (match v2 with
             | CbnVNeu (h0, sp2) ->
               (match h0 with
                | CbnNVar l2 ->
                  if reflect_nat l1 l2
                  then cbn_conv_cells d0 lvl sp1 sp2 rs s
                  else CbnCOk ((false, rs), s)
                | CbnNConst _ -> CbnCOk ((false, rs), s))
             | _ -> CbnCOk ((false, rs), s))
          | CbnNConst h1 ->
            (match v2 with
             | CbnVNeu (h0, sp2) ->
               (match h0 with
                | CbnNVar _ -> CbnCOk ((false, rs), s)
                | CbnNConst h2 ->
                  if cbn_cmp_term cf x_type x Conv (length sp1) h1 h2
                  then cbn_conv_cells d0 lvl sp1 sp2 rs s
                  else CbnCOk ((false, rs), s))
             | _ -> CbnCOk ((false, rs), s)))
       | CbnVOpen (e1, c1) ->
         (match v2 with
          | CbnVOpen (e2, c2) ->
            (match c1.cbn_c_term with
             | Coq_tSort s1 ->
               (match c2.cbn_c_term with
                | Coq_tSort s2 ->
                  CbnCOk (((cbn_cmp_sort cf x_type x le s1 s2), rs), s)
                | _ -> CbnCOk ((false, rs), s))
             | Coq_tProd (na1, a1, b1) ->
               (match c2.cbn_c_term with
                | Coq_tProd (na2, a2, b2) ->
                  if eqb_binder_annot na1 na2
                  then (match cbn_conv_term0 d0 lvl Conv e1
                                (cbn_child c1 N0 a1) e2 (cbn_child c2 N0 a2)
                                ((CbnRE e1) :: ((CbnRE e2) :: rs)) s with
                        | CbnCOk x0 ->
                          let (p, s0) = x0 in
                          let (b, rs0) = p in
                          if b
                          then (match rs0 with
                                | [] -> CbnCFail CbnWRoots
                                | c :: l ->
                                  (match c with
                                   | CbnRE e3 ->
                                     (match l with
                                      | [] -> CbnCFail CbnWRoots
                                      | c0 :: rs1 ->
                                        (match c0 with
                                         | CbnRE e4 ->
                                           (match cbn_alloc (CbnCDone
                                                    (CbnVNeu ((CbnNVar lvl),
                                                    []))) ((CbnRE
                                                    e3) :: ((CbnRE
                                                    e4) :: rs1)) s0 with
                                            | CbnCOk x1 ->
                                              let (p0, s1) = x1 in
                                              let (x2, rs2) = p0 in
                                              (match rs2 with
                                               | [] -> CbnCFail CbnWRoots
                                               | c3 :: l0 ->
                                                 (match c3 with
                                                  | CbnRE e5 ->
                                                    (match l0 with
                                                     | [] ->
                                                       CbnCFail CbnWRoots
                                                     | c4 :: rs3 ->
                                                       (match c4 with
                                                        | CbnRE e6 ->
                                                          cbn_conv_term0 d0
                                                            (S lvl) le
                                                            (cbn_env_push
                                                              (CbnSAddr x2)
                                                              e5)
                                                            (cbn_child c1
                                                              (Npos
                                                              BinNums.Coq_xH)
                                                              b1)
                                                            (cbn_env_push
                                                              (CbnSAddr x2)
                                                              e6)
                                                            (cbn_child c2
                                                              (Npos
                                                              BinNums.Coq_xH)
                                                              b2)
                                                            rs3 s1
                                                        | _ ->
                                                          CbnCFail CbnWRoots))
                                                  | _ -> CbnCFail CbnWRoots))
                                            | CbnCFail w -> CbnCFail w)
                                         | _ -> CbnCFail CbnWRoots))
                                   | _ -> CbnCFail CbnWRoots))
                          else CbnCOk ((false, (skipn (S (S O)) rs0)), s0)
                        | CbnCFail w -> CbnCFail w)
                  else CbnCOk ((false, rs), s)
                | _ -> CbnCOk ((false, rs), s))
             | Coq_tPrim _ ->
               (match c2.cbn_c_term with
                | Coq_tPrim _ ->
                  (match cbn_rb_susp nctx d0 lvl e1 c1.cbn_c_term s with
                   | CbnCOk x0 ->
                     let (t1, s0) = x0 in
                     (match cbn_rb_susp nctx d0 lvl e2 c2.cbn_c_term s0 with
                      | CbnCOk x1 ->
                        let (t2, s1) = x1 in
                        CbnCOk (((cbn_cmp_term cf x_type x Conv O t1 t2),
                        rs), s1)
                      | CbnCFail w -> CbnCFail w)
                   | CbnCFail w -> CbnCFail w)
                | _ -> CbnCOk ((false, rs), s))
             | _ -> CbnCOk ((false, rs), s))
          | _ -> CbnCOk ((false, rs), s))
       | CbnVStuck (e1, c1, sp1) ->
         (match v2 with
          | CbnVStuck (e2, c2, sp2) ->
            if reflect_nat (length sp1) (length sp2)
            then (match match c1.cbn_c_term with
                        | Coq_tCase (_, _, _, _) ->
                          (match c2.cbn_c_term with
                           | Coq_tCase (_, _, _, _) ->
                             cbn_case_cong d0 lvl e1 c1 e2 c2 ((CbnRV
                               v1) :: ((CbnRV v2) :: rs)) s
                           | _ ->
                             CbnCOk ((false, ((CbnRV v1) :: ((CbnRV
                               v2) :: rs))), s))
                        | _ ->
                          CbnCOk ((false, ((CbnRV v1) :: ((CbnRV
                            v2) :: rs))), s) with
                  | CbnCOk x0 ->
                    let (p, s0) = x0 in
                    let (b, rs0) = p in
                    (match rs0 with
                     | [] -> CbnCFail CbnWRoots
                     | c :: l ->
                       (match c with
                        | CbnRV v ->
                          (match v with
                           | CbnVStuck (e3, c3, sp3) ->
                             (match l with
                              | [] -> CbnCFail CbnWRoots
                              | c0 :: rs1 ->
                                (match c0 with
                                 | CbnRV v0 ->
                                   (match v0 with
                                    | CbnVStuck (e4, c4, sp4) ->
                                      if b
                                      then cbn_conv_cells d0 lvl sp3 sp4 rs1
                                             s0
                                      else (match cbn_rb_susp nctx d0 lvl e3
                                                    c3.cbn_c_term s0 with
                                            | CbnCOk x1 ->
                                              let (t1, s1) = x1 in
                                              (match cbn_rb_susp nctx d0 lvl
                                                       e4 c4.cbn_c_term s1 with
                                               | CbnCOk x2 ->
                                                 let (t2, s2) = x2 in
                                                 if cbn_cmp_term cf x_type x
                                                      Conv (length sp3) t1 t2
                                                 then cbn_conv_cells d0 lvl
                                                        sp3 sp4 rs1 s2
                                                 else CbnCOk ((false, rs1),
                                                        s2)
                                               | CbnCFail w -> CbnCFail w)
                                            | CbnCFail w -> CbnCFail w)
                                    | _ -> CbnCFail CbnWRoots)
                                 | _ -> CbnCFail CbnWRoots))
                           | _ -> CbnCFail CbnWRoots)
                        | _ -> CbnCFail CbnWRoots))
                  | CbnCFail w -> CbnCFail w)
            else CbnCOk ((false, rs), s)
          | _ -> CbnCOk ((false, rs), s)))
  and cbn_conv_value d lvl le v1 v2 rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
      (match cbn_tick s with
       | Some s0 ->
         let same = fun e1 c1 e2 c2 spines ->
           match cbn_conv_same_code d0 lvl e1 c1 e2 c2 ((CbnRV v1) :: ((CbnRV
                   v2) :: rs)) s0 with
           | CbnCOk x0 ->
             let (p, s1) = x0 in
             let (b, rs0) = p in
             (match rs0 with
              | [] -> CbnCFail CbnWRoots
              | c :: l ->
                (match c with
                 | CbnRA _ -> CbnCFail CbnWRoots
                 | CbnRSl _ -> CbnCFail CbnWRoots
                 | CbnRE _ -> CbnCFail CbnWRoots
                 | CbnRV v3 ->
                   (match l with
                    | [] -> CbnCFail CbnWRoots
                    | c0 :: rs1 ->
                      (match c0 with
                       | CbnRA _ -> CbnCFail CbnWRoots
                       | CbnRSl _ -> CbnCFail CbnWRoots
                       | CbnRE _ -> CbnCFail CbnWRoots
                       | CbnRV v4 ->
                         if b
                         then if spines
                              then cbn_conv_cells d0 lvl (cbn_spine_of v3)
                                     (cbn_spine_of v4) rs1 s1
                              else CbnCOk ((true, rs1), s1)
                         else cbn_conv_rows d0 lvl le v3 v4 rs1 s1
                       | _ -> CbnCFail CbnWRoots))
                 | _ -> CbnCFail CbnWRoots))
           | CbnCFail w -> CbnCFail w
         in
         (match v1 with
          | CbnVLam (e1, c1) ->
            (match v2 with
             | CbnVLam (e2, c2) -> same e1 c1 e2 c2 false
             | _ -> cbn_conv_rows d0 lvl le v1 v2 rs s0)
          | CbnVFix (e1, c1, i1, sp1) ->
            (match v2 with
             | CbnVFix (e2, c2, i2, sp2) ->
               if (&&) (reflect_nat i1 i2)
                    (reflect_nat (length sp1) (length sp2))
               then same e1 c1 e2 c2 true
               else cbn_conv_rows d0 lvl le v1 v2 rs s0
             | _ -> cbn_conv_rows d0 lvl le v1 v2 rs s0)
          | CbnVStuckFix (e1, c1, i1, sp1) ->
            (match v2 with
             | CbnVStuckFix (e2, c2, i2, sp2) ->
               if (&&) (reflect_nat i1 i2)
                    (reflect_nat (length sp1) (length sp2))
               then same e1 c1 e2 c2 true
               else cbn_conv_rows d0 lvl le v1 v2 rs s0
             | _ -> cbn_conv_rows d0 lvl le v1 v2 rs s0)
          | CbnVOpen (e1, c1) ->
            (match v2 with
             | CbnVOpen (e2, c2) -> same e1 c1 e2 c2 false
             | _ -> cbn_conv_rows d0 lvl le v1 v2 rs s0)
          | CbnVStuck (e1, c1, sp1) ->
            (match v2 with
             | CbnVStuck (e2, c2, sp2) ->
               if reflect_nat (length sp1) (length sp2)
               then same e1 c1 e2 c2 true
               else cbn_conv_rows d0 lvl le v1 v2 rs s0
             | _ -> cbn_conv_rows d0 lvl le v1 v2 rs s0)
          | _ -> cbn_conv_rows d0 lvl le v1 v2 rs s0)
       | None -> CbnCFail CbnWSteps)
  in cbn_conv_term0

(** val cbn_run :
    checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context ->
    nat -> conv_pb -> term -> term -> cbn_answer **)

let cbn_run cf x_type x _UU0393_ nctx le t0 u =
  let (c1, s) = cbn_new_entry cf x_type x t0 [] cbn_init in
  let (c2, s0) = cbn_new_entry cf x_type x u [] s in
  (match cbn_conv_term cf x_type x _UU0393_ nctx cbn_depth nctx le
           cbn_env_empty c1 cbn_env_empty c2 [] s0 with
   | CbnCOk x0 ->
     let (p, bet2428_s) = x0 in let (b, _) = p in
     Bet2428_probe.machine_ok b cbn_steps bet2428_s.cbn_st_steps;
     if b then CbnYes else CbnNoRule
   | CbnCFail w ->
     (if Bet2428_probe.on then
        match w with
        | CbnWDepth -> Bet2428_probe.machine_fail "CbnWDepth" None
        | CbnWSteps -> Bet2428_probe.machine_fail "CbnWSteps" (Some cbn_steps)
        | CbnWDangling -> Bet2428_probe.machine_fail "CbnWDangling" None
        | CbnWBusy -> Bet2428_probe.machine_fail "CbnWBusy" None
        | CbnWShape -> Bet2428_probe.machine_fail "CbnWShape" None
        | CbnWCtx -> Bet2428_probe.machine_fail "CbnWCtx" None
        | CbnWDelta -> Bet2428_probe.machine_fail "CbnWDelta" None
        | CbnWGcDangling -> Bet2428_probe.machine_fail "CbnWGcDangling" None
        | CbnWGcFuel -> Bet2428_probe.machine_fail "CbnWGcFuel" None
        | CbnWRoots -> Bet2428_probe.machine_fail "CbnWRoots" None);
     CbnFail w)

(** val cbn_conv_answer :
    checker_flags -> abstract_env_impl -> __ -> conv_pb ->
    PCUICEnvironment.context -> term -> term -> cbn_answer **)

let cbn_conv_answer cf x_type x le _UU0393_ t0 u =
  cbn_run cf x_type x _UU0393_ (length _UU0393_) le t0 u

(** val cbn_conv :
    checker_flags -> abstract_env_impl -> __ -> conv_pb ->
    PCUICEnvironment.context -> term -> term -> bool **)

let cbn_conv cf x_type x le _UU0393_ t0 u =
  match cbn_conv_answer cf x_type x le _UU0393_ t0 u with
  | CbnYes -> true
  | _ -> false
