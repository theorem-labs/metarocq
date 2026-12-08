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

val cbn_key_succ : positive -> positive

val cbn_key_eqb : positive -> positive -> bool

val cbn_key_of_succ_nat : nat -> positive

val cbn_get2 : positive -> positive -> 'a1 PTree.t PTree.t -> 'a1 option

val cbn_set2 :
  positive -> positive -> 'a1 -> 'a1 PTree.t PTree.t -> 'a1 PTree.t PTree.t

type cbn_haddr =
  BinNums.positive
  (* singleton inductive, whose constructor was CbnHAddr *)

val cbn_haddr_eqb : cbn_haddr -> cbn_haddr -> bool

type cbn_fuel =
| CbnFO
| CbnFS of (unit -> cbn_fuel)

val cbn_fuel_of_pos : BinNums.positive -> (unit -> cbn_fuel) -> cbn_fuel

val cbn_depth : cbn_fuel

val cbn_steps : coq_N

val cbn_gc_min : coq_N

val cbn_gc_room : coq_N -> coq_N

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

val cbn_inst_code : Instance.t -> term -> term

type cbn_code = { cbn_c_entry : positive; cbn_c_path : positive;
                  cbn_c_term : term }

val cbn_path_nil : positive

val cbn_wrap_bits : BinNums.positive -> positive -> nat -> positive * nat

val cbn_wrap_zeros : nat -> positive -> positive

val cbn_path_push : coq_N -> positive -> positive

val cbn_child : cbn_code -> coq_N -> term -> cbn_code

val cbn_case_param_step : coq_N -> coq_N

val cbn_case_branch_step : coq_N -> coq_N

val cbn_same_id : cbn_code -> cbn_code -> bool

val cbn_occ : nat -> term -> nat

val cbn_hmask : coq_N

val cbn_hmix : coq_N -> coq_N -> coq_N

val cbn_hash_string : coq_N -> String.t -> coq_N

val cbn_thash : term -> coq_N

type cbn_slot =
| CbnSAddr of cbn_haddr
| CbnSInl of cbn_slot list * nat * nat * cbn_code

type cbn_env = { cbn_ev_vals : cbn_slot list; cbn_ev_nvals : nat;
                 cbn_ev_goff : nat }

val cbn_env_empty : cbn_env

val cbn_env_push : cbn_slot -> cbn_env -> cbn_env

val cbn_env_push_addrs : cbn_haddr list -> cbn_env -> cbn_env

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

val cbn_spine_of : cbn_value -> cbn_haddr list

val cbn_add_spine : cbn_value -> cbn_haddr list -> cbn_value option

val cbn_rn_slot :
  (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_slot -> 'a1 ->
  (cbn_slot * 'a1) cbn_res

val cbn_rn_slots :
  (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_slot list -> 'a1 ->
  (cbn_slot list * 'a1) cbn_res

val cbn_rn_addrs :
  (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_haddr list -> 'a1 ->
  (cbn_haddr list * 'a1) cbn_res

val cbn_rn_env :
  (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_env -> 'a1 ->
  (cbn_env * 'a1) cbn_res

val cbn_rn_value :
  (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_value -> 'a1 ->
  (cbn_value * 'a1) cbn_res

val cbn_rn_cell :
  (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_cell -> 'a1 ->
  (cbn_cell * 'a1) cbn_res

val cbn_rn_root :
  (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_root -> 'a1 ->
  (cbn_root * 'a1) cbn_res

val cbn_rn_roots :
  (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_root list -> 'a1 ->
  (cbn_root list * 'a1) cbn_res

val cbn_rn_tree' :
  (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_haddr PTree.tree' ->
  'a1 -> (cbn_haddr PTree.tree' * 'a1) cbn_res

val cbn_rn_ptree :
  (cbn_haddr -> 'a1 -> (cbn_haddr * 'a1) cbn_res) -> cbn_haddr PTree.t -> 'a1
  -> (cbn_haddr PTree.t * 'a1) cbn_res

type 'a cbn_btree =
| CbnBLeaf of 'a
| CbnBNode of 'a cbn_btree * 'a cbn_btree
| CbnBEmpty

type 'a cbn_digit =
| CbnDZero
| CbnDOne of 'a cbn_btree

type 'a cbn_bheap = 'a cbn_digit list

val cbn_bh_carry : 'a1 cbn_btree -> 'a1 cbn_bheap -> 'a1 cbn_bheap

val cbn_bh_cons : 'a1 -> 'a1 cbn_bheap -> 'a1 cbn_bheap

val cbn_bh_holes : BinNums.positive -> 'a1 cbn_bheap

type cbn_bpath =
| CbnPEnd
| CbnPL of cbn_bpath
| CbnPR of cbn_bpath

val cbn_bh_top :
  'a1 cbn_bheap -> cbn_bpath -> ('a1 cbn_btree * cbn_bpath) option -> ('a1
  cbn_btree * cbn_bpath) option

val cbn_bh_scan :
  BinNums.positive -> 'a1 cbn_bheap -> cbn_bpath -> ('a1
  cbn_btree * cbn_bpath) option -> ('a1 cbn_btree * cbn_bpath) option

val cbn_bh_find :
  cbn_haddr -> 'a1 cbn_bheap -> ('a1 cbn_btree * cbn_bpath) option

val cbn_bt_get : cbn_bpath -> 'a1 cbn_btree -> 'a1 option

val cbn_bt_set : cbn_bpath -> 'a1 -> 'a1 cbn_btree -> 'a1 cbn_btree option

val cbn_bh_put :
  cbn_bpath -> 'a1 cbn_btree -> 'a1 cbn_bheap -> 'a1 cbn_bheap option

val cbn_bh_get : cbn_haddr -> 'a1 cbn_bheap -> 'a1 option

val cbn_bh_upd : cbn_haddr -> 'a1 -> 'a1 cbn_bheap -> 'a1 cbn_bheap option

type cbn_delta_memo =
| CbnDAxiom
| CbnDBody of term * ((Instance.t * positive) * term) list

val cbn_dirpath_eqb : dirpath -> dirpath -> bool

val cbn_modpath_eqb : modpath -> modpath -> bool

val cbn_inductive_eqb : inductive -> inductive -> bool

val cbn_case_info_eqb : case_info -> case_info -> bool

type cbn_dtrie =
| CbnDTNil
| CbnDTNode of (modpath * cbn_delta_memo) list * cbn_dtrie * cbn_dtrie

val cbn_dt_child : bool -> cbn_dtrie -> cbn_dtrie

val cbn_dt_byte : byte -> cbn_dtrie -> cbn_dtrie

val cbn_dt_walk : String.t -> cbn_dtrie -> cbn_dtrie

val cbn_mp_find :
  modpath -> (modpath * cbn_delta_memo) list -> cbn_delta_memo option

val cbn_dt_find : kername -> cbn_dtrie -> cbn_delta_memo option

val cbn_dt_upd_child :
  bool -> (cbn_dtrie -> cbn_dtrie) -> cbn_dtrie -> cbn_dtrie

val cbn_dt_upd_byte :
  byte -> (cbn_dtrie -> cbn_dtrie) -> cbn_dtrie -> cbn_dtrie

val cbn_dt_upd :
  String.t -> (cbn_dtrie -> cbn_dtrie) -> cbn_dtrie -> cbn_dtrie

val cbn_mp_set :
  modpath -> cbn_delta_memo -> (modpath * cbn_delta_memo) list ->
  (modpath * cbn_delta_memo) list

val cbn_dt_add : kername -> cbn_delta_memo -> cbn_dtrie -> cbn_dtrie

type cbn_memo = { cbn_m_codes : cbn_code_entry PTree.t;
                  cbn_m_ncode : positive; cbn_m_delta : cbn_dtrie;
                  cbn_m_once : bool PTree.t PTree.t;
                  cbn_m_hash : coq_N PTree.t PTree.t;
                  cbn_m_ceq : bool PTree.t PTree.t PTree.t PTree.t }

type cbn_state = { cbn_st_heap : cbn_cell cbn_bheap;
                   cbn_st_next : BinNums.positive; cbn_st_room : coq_N;
                   cbn_st_steps : coq_N; cbn_st_gam : cbn_haddr PTree.t;
                   cbn_st_memo : cbn_memo }

val cbn_memo_empty : cbn_memo

val cbn_init : cbn_state

val cbn_tick : cbn_state -> cbn_state option

val cbn_heap_get : cbn_haddr -> cbn_state -> cbn_cell option

val cbn_heap_upd : cbn_haddr -> cbn_cell -> cbn_state -> cbn_state option

val cbn_alloc_now : cbn_cell -> cbn_state -> cbn_haddr * cbn_state

val cbn_set_memo : cbn_memo -> cbn_state -> cbn_state

val cbn_set_gam : cbn_haddr PTree.t -> cbn_state -> cbn_state

val cbn_memo_add_entry : cbn_code_entry -> cbn_memo -> positive * cbn_memo

val cbn_memo_set_delta : cbn_dtrie -> cbn_memo -> cbn_memo

val cbn_memo_set_once : bool PTree.t PTree.t -> cbn_memo -> cbn_memo

val cbn_memo_set_hash : coq_N PTree.t PTree.t -> cbn_memo -> cbn_memo

val cbn_memo_set_ceq :
  bool PTree.t PTree.t PTree.t PTree.t -> cbn_memo -> cbn_memo

type cbn_gc_state = { cbn_g_old : cbn_cell cbn_bheap;
                      cbn_g_heap : cbn_cell cbn_bheap;
                      cbn_g_next : BinNums.positive }

val cbn_gc_copy :
  cbn_fuel -> cbn_haddr -> cbn_gc_state -> (cbn_haddr * cbn_gc_state) cbn_res

val cbn_collect :
  cbn_root list -> cbn_state -> (cbn_root list * cbn_state) cbn_res

val cbn_gc_due : cbn_state -> bool

val cbn_find_inst :
  Instance.t -> ((Instance.t * positive) * term) list -> (positive * term)
  option

val cbn_is_assum : term context_decl -> bool

val cbn_case_ctx_ok :
  PCUICEnvironment.context -> PCUICEnvironment.context -> bool

val cbn_list_set : 'a1 list -> nat -> 'a1 -> 'a1 list

val cbn_slot_lit : cbn_slot -> cbn_state -> prim_lit option

val cbn_slot_lits :
  cbn_slot list -> cbn_state -> (prim_lit list, nat * cbn_slot) sum

val cbn_value_is_lit : cbn_value -> bool

type cbn_prim_step =
| CbnPStuck
| CbnPFire of term * cbn_slot list
| CbnPForce of nat * cbn_slot

val cbn_wf_term_univs :
  checker_flags -> abstract_env_impl -> __ -> term -> bool

val cbn_cmp_term :
  checker_flags -> abstract_env_impl -> __ -> conv_pb -> nat -> term -> term
  -> bool

val cbn_cmp_sort :
  checker_flags -> abstract_env_impl -> __ -> conv_pb -> Sort.t -> Sort.t ->
  bool

val cbn_cmp_level_conv :
  checker_flags -> abstract_env_impl -> __ -> Level.t -> Level.t -> bool

val cbn_new_entry :
  checker_flags -> abstract_env_impl -> __ -> term -> Instance.t -> cbn_state
  -> cbn_code * cbn_state

val cbn_entry_wf : positive -> cbn_state -> bool

val cbn_once_body : cbn_code -> cbn_state -> bool * cbn_state

val cbn_code_hash : cbn_code -> cbn_state -> coq_N * cbn_state

val cbn_ceq_get : cbn_code -> cbn_code -> cbn_state -> bool option

val cbn_ceq_set : cbn_code -> cbn_code -> bool -> cbn_state -> cbn_state

val cbn_code_eq :
  checker_flags -> abstract_env_impl -> __ -> cbn_code -> cbn_code ->
  cbn_state -> bool * cbn_state

val cbn_alloc :
  cbn_cell -> cbn_root list -> cbn_state -> ((cbn_haddr * cbn_root
  list) * cbn_state) cbn_res

val cbn_delta_new :
  checker_flags -> abstract_env_impl -> __ -> kername -> Instance.t -> term
  -> ((Instance.t * positive) * term) list -> cbn_state ->
  cbn_code * cbn_state

val cbn_delta :
  checker_flags -> abstract_env_impl -> __ -> kername -> Instance.t ->
  cbn_state -> (cbn_code option * cbn_state) cbn_res

val cbn_readback :
  checker_flags -> abstract_env_impl -> __ -> prim_shape -> prim_result ->
  term option

val cbn_prim_step_of :
  checker_flags -> abstract_env_impl -> __ -> kername -> cbn_slot list ->
  cbn_state -> cbn_prim_step

val cbn_gam :
  checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context -> nat
  -> nat -> cbn_root list -> cbn_state -> ((cbn_haddr * cbn_root
  list) * cbn_state) cbn_res

val cbn_env_var :
  checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context -> nat
  -> nat -> cbn_env -> cbn_root list -> cbn_state -> ((cbn_slot * cbn_root
  list) * cbn_state) cbn_res

val cbn_arg_slot :
  checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context -> nat
  -> cbn_env -> cbn_code -> cbn_root list -> cbn_state ->
  ((cbn_slot * cbn_root list) * cbn_state) cbn_res

val cbn_materialize :
  checker_flags -> abstract_env_impl -> __ -> cbn_slot -> cbn_root list ->
  cbn_state -> ((cbn_haddr * cbn_root list) * cbn_state) cbn_res

val cbn_slots_has_inl : cbn_slot list -> bool

val cbn_bind :
  checker_flags -> abstract_env_impl -> __ -> cbn_slot -> cbn_code ->
  cbn_root list -> cbn_state -> ((cbn_slot * cbn_root list) * cbn_state)
  cbn_res

val cbn_mat_all :
  checker_flags -> abstract_env_impl -> __ -> cbn_fuel -> cbn_slot list ->
  cbn_root list -> cbn_state -> ((cbn_haddr list * cbn_root
  list) * cbn_state) cbn_res

val cbn_push_fix_cells :
  cbn_env -> cbn_code -> nat -> nat -> cbn_env -> cbn_root list -> cbn_state
  -> ((cbn_env * cbn_root list) * cbn_state) cbn_res

val cbn_push_fresh :
  nat -> nat -> cbn_env -> cbn_env -> cbn_root list -> cbn_state ->
  ((((nat * cbn_env) * cbn_env) * cbn_root list) * cbn_state) cbn_res

val cbn_eval_slot :
  checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context -> nat
  -> cbn_fuel -> cbn_slot -> cbn_slot list -> cbn_root list -> cbn_state ->
  ((cbn_value * cbn_root list) * cbn_state) cbn_res

val cbn_whnf :
  checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context -> nat
  -> cbn_fuel -> cbn_env -> cbn_code -> cbn_slot list -> cbn_root list ->
  cbn_state -> ((cbn_value * cbn_root list) * cbn_state) cbn_res

val cbn_map_st :
  ('a1 -> 'a3 -> ('a2 * 'a3) cbn_res) -> 'a1 list -> 'a3 -> ('a2 list * 'a3)
  cbn_res

val cbn_rb_susp :
  nat -> cbn_fuel -> nat -> cbn_env -> term -> cbn_state ->
  (term * cbn_state) cbn_res

val cbn_slot_same : cbn_slot -> cbn_slot -> bool

val cbn_susp_same : cbn_haddr -> cbn_haddr -> cbn_state -> bool

val cbn_conv_term :
  checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context -> nat
  -> cbn_fuel -> nat -> conv_pb -> cbn_env -> cbn_code -> cbn_env -> cbn_code
  -> cbn_root list -> cbn_state -> ((bool * cbn_root list) * cbn_state)
  cbn_res

val cbn_run :
  checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context -> nat
  -> conv_pb -> term -> term -> cbn_answer

val cbn_conv_answer :
  checker_flags -> abstract_env_impl -> __ -> conv_pb ->
  PCUICEnvironment.context -> term -> term -> cbn_answer

val cbn_conv :
  checker_flags -> abstract_env_impl -> __ -> conv_pb ->
  PCUICEnvironment.context -> term -> term -> bool
