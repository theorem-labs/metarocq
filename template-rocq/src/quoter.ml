open Names
open Entries
open Declarations
open Pp

open Tm_util
open Reification

let inductive_sort mip = mip.mind_sort

let cast_prop = ref (false)

(* whether Set Template Cast Propositions is on, as needed for erasure in Certicoq *)
let is_cast_prop () = !cast_prop

let metarocq_cat = match CWarnings.get_category "metarocq" with
  | There c -> c
  | OtherType -> assert false
  | NotThere -> CWarnings.create_category ~name:"metarocq" ()

let make_warning_if_not_exist w =
  match CWarnings.get_warning w with
  | There w -> w
  | OtherType -> assert false (* used as category *)
  | NotThere -> CWarnings.create_warning ~name:w ~from:[metarocq_cat] ()

let warn_primitive_turned_into_axiom =
  CWarnings.create_in (make_warning_if_not_exist "primitive-turned-into-axiom")
          Pp.(fun prim -> str "Quoting primitive " ++ str prim ++ str " into an axiom.")

let warn_symbol_turned_into_axiom =
  CWarnings.create_in (make_warning_if_not_exist "symbol-turned-into-axiom")
          Pp.(fun prim -> str "Quoting symbol " ++ str prim ++ str " into an axiom.")
let warn_ignoring_private_polymorphic_universes =
  CWarnings.create_in (make_warning_if_not_exist "private-polymorphic-universes-ignored")
          Pp.(fun () -> str "Ignoring private polymorphic universes.")

(* The one read of an opaque constant's proof, for every quotation that reads
   opaque proofs ([~bypass:true]): its private polymorphic universes are
   dropped, with a warning. *)
let force_opaque_proof opaque_access lc =
  let c, univs = Global.force_proof opaque_access lc in
  (match univs with
   | Opaqueproof.PrivateMonomorphic () -> ()
   | Opaqueproof.PrivatePolymorphic csts ->
     if not (Univ.ContextSet.is_empty csts) then
       warn_ignoring_private_polymorphic_universes ());
  c

let toDecl (old: Name.t Constr.binder_annot * ((Constr.constr) option) * Constr.constr) : Constr.rel_declaration =
  let (name,value,typ) = old in
  match value with
  | Some value -> Context.Rel.Declaration.LocalDef (name,value,typ)
  | None -> Context.Rel.Declaration.LocalAssum (name,typ)


let hnf_type env ty =
  let rec hnf_type continue ty =
    match Constr.kind ty with
      Constr.Prod (n,t,b) -> Constr.mkProd (n,t,hnf_type true b)
    | Constr.LetIn _
      | Constr.Cast _
      | Constr.App _ when continue ->
       hnf_type false (Reduction.whd_all env ty)
    | _ -> ty
  in
  hnf_type true ty



(** The table in the quoted retroknowledge is keyed on the kername of the
    bodiless constant that declares the operation, so the checker computes
    with exactly the declarations the kernel has registered as primitives.
    The operations themselves are [Reification.prim_op]. *)

(** Which kernel primitive is a registered operation.  This match is
    exhaustive over [CPrimitives.t] and has no wildcard on purpose, and
    warning 8 is an error for it ([@@warning "@8"]): a kernel operation added
    or removed upstream is an OCaml compile error here, never a silently
    unquoted operation. *)
let prim_op_of_kernel (p : CPrimitives.t) : prim_op option =
  match p with
  | CPrimitives.Int63eq -> Some POInt63eq
  | CPrimitives.Int63lt -> Some POInt63lt
  | CPrimitives.Int63le -> Some POInt63le
  | CPrimitives.Int63land -> Some POInt63land
  | CPrimitives.Int63lor -> Some POInt63lor
  | CPrimitives.Int63lsl -> Some POInt63lsl
  | CPrimitives.Int63lsr -> Some POInt63lsr
  | CPrimitives.Int63sub -> Some POInt63sub
  | CPrimitives.Stringlength -> Some POStringlength
  | CPrimitives.Stringget -> Some POStringget
  (* Not in the table (§2 of the lane's design): no reduction rule fires. *)
  | CPrimitives.Int63head0 | CPrimitives.Int63tail0
  | CPrimitives.Int63add | CPrimitives.Int63mul | CPrimitives.Int63div
  | CPrimitives.Int63mod | CPrimitives.Int63divs | CPrimitives.Int63mods
  | CPrimitives.Int63asr | CPrimitives.Int63lxor
  | CPrimitives.Int63addc | CPrimitives.Int63subc
  | CPrimitives.Int63addCarryC | CPrimitives.Int63subCarryC
  | CPrimitives.Int63mulc | CPrimitives.Int63diveucl | CPrimitives.Int63div21
  | CPrimitives.Int63addMulDiv
  | CPrimitives.Int63lts | CPrimitives.Int63les
  | CPrimitives.Int63compare | CPrimitives.Int63compares
  | CPrimitives.Float64opp | CPrimitives.Float64abs | CPrimitives.Float64eq
  | CPrimitives.Float64lt | CPrimitives.Float64le | CPrimitives.Float64compare
  | CPrimitives.Float64equal | CPrimitives.Float64classify
  | CPrimitives.Float64add | CPrimitives.Float64sub | CPrimitives.Float64mul
  | CPrimitives.Float64div | CPrimitives.Float64sqrt
  | CPrimitives.Float64ofUint63 | CPrimitives.Float64normfr_mantissa
  | CPrimitives.Float64frshiftexp | CPrimitives.Float64ldshiftexp
  | CPrimitives.Float64next_up | CPrimitives.Float64next_down
  | CPrimitives.Arraymake | CPrimitives.Arrayget | CPrimitives.Arraydefault
  | CPrimitives.Arrayset | CPrimitives.Arraycopy | CPrimitives.Arraylength
  | CPrimitives.Stringmake | CPrimitives.Stringsub | CPrimitives.Stringcat
  | CPrimitives.Stringcompare -> None
  [@@warning "@8"]

(** {6 Kernel terms: a bounded hash, a cache, universe levels} *)

(* A hash of the top of a kernel term: at most [depth] levels deep and at
   most four children per node, so it costs O(1). [Constr.hash] traverses the
   whole term, which is exponential in the depth of sharing on large proofs. *)
let rec bounded_constr_hash depth trm =
  let open Hashset.Combine in
  let sub trm = if depth <= 1 then 0 else bounded_constr_hash (depth - 1) trm in
  let sub_array terms =
    let n = Array.length terms in
    let hash_at acc i = combine acc (sub (Array.unsafe_get terms i)) in
    if n <= 4 then CArray.fold_left_i (fun i acc _ -> hash_at acc i) n terms
    else hash_at (hash_at (hash_at (hash_at n 0) 1) (n - 2)) (n - 1)
  in
  match Constr.kind trm with
  | Constr.Rel i -> combinesmall 1 i
  | Constr.Var id -> combinesmall 2 (Id.hash id)
  | Constr.Sort s -> combinesmall 3 (Sorts.hash s)
  | Constr.Cast (c, _, t) -> combinesmall 4 (combine (sub c) (sub t))
  | Constr.Prod (_, t, b) -> combinesmall 5 (combine (sub t) (sub b))
  | Constr.Lambda (_, t, b) -> combinesmall 6 (combine (sub t) (sub b))
  | Constr.LetIn (_, v, t, b) -> combinesmall 7 (combine3 (sub v) (sub t) (sub b))
  | Constr.App (f, args) -> combinesmall 8 (combine (sub f) (sub_array args))
  | Constr.Const (c, u) -> combinesmall 9 (combine (Constant.CanOrd.hash c) (UVars.Instance.hash u))
  | Constr.Ind (ind, u) -> combinesmall 10 (combine (Ind.CanOrd.hash ind) (UVars.Instance.hash u))
  | Constr.Construct (c, u) -> combinesmall 11 (combine (Construct.CanOrd.hash c) (UVars.Instance.hash u))
  | Constr.Case (ci, _, pars, _, _, c, brs) ->
    combinesmall 12 (combine4 (Ind.CanOrd.hash ci.Constr.ci_ind) (sub_array pars) (Array.length brs) (sub c))
  | Constr.Fix ((_, i), (_, tys, bodies)) -> combinesmall 13 (combine3 i (sub_array tys) (sub_array bodies))
  | Constr.CoFix (i, (_, tys, bodies)) -> combinesmall 14 (combine3 i (sub_array tys) (sub_array bodies))
  | Constr.Proj (p, _, c) -> combinesmall 15 (combine (Projection.CanOrd.hash p) (sub c))
  | Constr.Evar (e, _) -> combinesmall 16 (Evar.hash e)
  | Constr.Meta n -> combinesmall 17 n
  | Constr.Int i -> combinesmall 18 (Uint63.hash i)
  | Constr.Float f -> combinesmall 19 (Float64.hash f)
  | Constr.String s -> combinesmall 20 (Pstring.hash s)
  | Constr.Array (_, elems, def, ty) -> combinesmall 21 (combine3 (sub_array elems) (sub def) (sub ty))

let initial_quote_cache_size = 1 lsl 10
let max_quote_cache_size = 1 lsl 22

(* A cache keyed by kernel terms, compared by physical equality.  It is
   direct-mapped: a slot holds one term and a collision evicts it, so a lookup
   costs O(1) whatever the hash quality.  With a chained table and a bounded
   hash, bucket scans took 78% of quotation time on large objects.  The arrays
   start filled with the first entry, which is a valid entry in every slot,
   and double up to [max_quote_cache_size] as entries are added.  A caller
   computes a term's [constr_cache_hash] once and passes it to the lookup and
   to the store that follows a miss. *)
type 'a constr_cache = {
  mutable cc_keys : Constr.t array;
  mutable cc_values : 'a array;
  mutable cc_adds : int;
}

let make_constr_cache () = { cc_keys = [||]; cc_values = [||]; cc_adds = 0 }

let constr_cache_hash trm = bounded_constr_hash 4 trm

let constr_cache_find cache hash trm =
  let keys = cache.cc_keys in
  if Array.length keys = 0 then None
  else
    let slot = hash land (Array.length keys - 1) in
    if Array.unsafe_get keys slot == trm then Some (Array.unsafe_get cache.cc_values slot)
    else None

let constr_cache_store keys values hash trm value =
  let slot = hash land (Array.length keys - 1) in
  Array.unsafe_set keys slot trm;
  Array.unsafe_set values slot value

let constr_cache_add cache hash trm value =
  let size = Array.length cache.cc_keys in
  if size = 0 then begin
    cache.cc_keys <- Array.make initial_quote_cache_size trm;
    cache.cc_values <- Array.make initial_quote_cache_size value
  end else begin
    if cache.cc_adds >= 2 * size && size < max_quote_cache_size then begin
      let keys = Array.make (2 * size) trm and values = Array.make (2 * size) value in
      let old_values = cache.cc_values in
      Array.iteri
        (fun slot key ->
           constr_cache_store keys values (constr_cache_hash key) key
             (Array.unsafe_get old_values slot))
        cache.cc_keys;
      cache.cc_keys <- keys;
      cache.cc_values <- values;
      cache.cc_adds <- 0
    end;
    cache.cc_adds <- cache.cc_adds + 1;
    constr_cache_store cache.cc_keys cache.cc_values hash trm value
  end

(* [f] memoized by physical equality ([constr_cache]): kernel terms are DAGs.
   [f] receives the memoized function for the subterms. *)
let memoize_constr f =
  let cache = make_constr_cache () in
  let rec memoized t =
    let hash = constr_cache_hash t in
    match constr_cache_find cache hash t with
    | Some value -> value
    | None ->
      let value = f memoized t in
      constr_cache_add cache hash t value;
      value
  in
  memoized

let universes_of_ctx ctx =
  Context.Rel.fold_inside (fun univs d -> Univ.Level.Set.union univs
    (Context.Rel.Declaration.fold_constr (fun c univs -> Univ.Level.Set.union univs (Vars.universes_of_constr c)) d univs))
    ~init:Univ.Level.Set.empty ctx

let universes_of_mib mib =
  let pars = mib.mind_params_ctxt in
  let univs = universes_of_ctx pars in
  Array.fold_left
    (fun univs oib ->
       let univs =
         Univ.Level.Set.union univs
           (universes_of_ctx oib.mind_arity_ctxt)
       in
       let univs =
         Array.fold_left
           (fun univs cty ->
              Univ.Level.Set.union univs (Vars.universes_of_constr cty))
           univs oib.mind_user_lc
       in
       Array.fold_left
         (fun univs (ctx, cty) ->
            let univs =
              Univ.Level.Set.union univs (universes_of_ctx ctx)
            in
            Univ.Level.Set.union univs (Vars.universes_of_constr cty))
         univs oib.mind_nf_lc)
    univs mib.mind_packets

(** {6 The implementation view of sealed modules}

    [Quoter.quote_term_rec ~implementation_view:true], which only SafeCheck's
    [quote_safecheck_program] asks for, gives each constant of a sealed module
    with its implementation's body and type, after each functor application,
    and one more declaration [<label>@sig] that SafeCheck checks to show that
    the implementation meets the signature ([check_declaration]).  An
    inductive that a signature states stays the signature's, the global
    environment's.  [resolve_constant] and [resolve_inductive] hold the rule,
    and [renamed_inductive] and [resolver_renamings] its row 17 (the rule
    table of dispatch://BET-2429's spec: rows 1-26 and E1-E24).  A row-17
    renaming of an implementation inductive [N.t] to the signature's [M.t]
    holds inside [M]'s implementation only: a declaration that names [N.t] and
    that [M]'s implementation reaches is given there as a renamed copy, under
    a name no Rocq user can write, and keeps [N.t] everywhere else
    ([View.prepare]).  Every other caller of the quoter keeps the global
    environment's declarations.

    A module is sealed when it or a module above it has a signature
    ([mod_type_alg = Some _]) and an implementation ([Struct] or
    [Algebraic]), or is the result of applying such a functor.  A declaration
    belongs to the module of its canonical name.  Outside every sealed module
    the global environment holds the implementation's declarations (rows 1, 2,
    3, 13); inside one, the implementation is read from [mod_expr] by the walk
    below.

    Some comments rely on facts measured once, each by a run whose output's
    gs:// path the comment gives, on three builds of Rocq 9.2+rc2: H0, the
    9.2+rc2 release; H1, commit e2bcbced; H1vt, commit 07e45e36.  Facts (a) to
    (d) are named after those runs. *)
module Implementation =
struct
  open Mod_declarations

  (* Row 14 and row E14: one fixed text each, naming the declaration.  The test
     command [MetaRocq Test Quoter Implementation Error] reads these prefixes. *)
  let unreadable_prefix = "SafeCheck's quoter cannot read the implementation of "
  let absent_prefix = "SafeCheck's quoter finds "
  let absent_suffix = " in neither the environment nor any module implementation."

  let unreadable kn =
    CErrors.user_err Pp.(str unreadable_prefix ++ KerName.print kn ++ str ".")

  let absent kn =
    CErrors.user_err Pp.(str absent_prefix ++ KerName.print kn ++ str absent_suffix)

  (* Rocq refuses each sealing whose implementation and signature have
     universe contexts of different sizes, on H1 and on H0 (fact (c):
     gs://theorem-build-io/results/BET-2429/facts/c-H1/bet2429-probe-h1-2qjc6-vrlc2/summary.tsv
     and facts/c-H0/bet2429-probe-h0-fkp76-gfl9d/summary.tsv), so this error
     is a guard, not a case the quoter expects to meet. *)
  let universe_mismatch kn =
    CErrors.user_err
      Pp.(str "SafeCheck's quoter cannot check " ++ KerName.print kn
          ++ str " against its signature: their universe contexts differ in size.")

  (* A failure while quoting a declaration's body or type, with the
     declaration's name; [quote_term_rec] raises it as a user error. *)
  exception Declaration_failure of Pp.t

  let declaration_failure part kn e =
    match e with
    | Declaration_failure _ -> raise e
    | e when CErrors.noncritical e ->
      raise (Declaration_failure
               Pp.(str "SafeCheck's quoter failed on the " ++ str part ++ str " of "
                   ++ KerName.print kn ++ str ": " ++ CErrors.print e))
    | e -> raise e

  (* Test hook of [MetaRocq Test Quoter Implementation Error]: the next read
     of the implementation of the module so named (by [ModPath.to_string])
     finds no field, once. *)
  let reader_failure : string option ref = ref None

  (* A violated invariant of the implementation walk: row 14. *)
  exception Unreadable

  type field_index = {
    constants : constant_body Id.Map.t;
    minds : mutual_inductive_body Id.Map.t;
    modules : module_body Id.Map.t;
    mind_canonical : KerName.t Id.Map.t;
    (* For each inductive label, the canonical name that the implementation's
       resolver gives it ([N.t] for an [Include N]). *)
  }

  let empty_index =
    { constants = Id.Map.empty; minds = Id.Map.empty; modules = Id.Map.empty;
      mind_canonical = Id.Map.empty }

  let index_fields (struc : structure_body) =
    List.fold_left
      (fun index (label, field) ->
         match field with
         | SFBconst cb -> { index with constants = Id.Map.add label cb index.constants }
         | SFBmind mib -> { index with minds = Id.Map.add label mib index.minds }
         | SFBmodule mb -> { index with modules = Id.Map.add label mb index.modules }
         | _ -> index)
      empty_index struc

  (* The state of one quotation: made by each [quote_term_rec] call and
     dropped at its end, never global (vernac/assumptions.ml keeps its index
     in a global, [modcache], so this code does not call it). *)
  type state = {
    env : Environ.env;
    current : ModPath.t;
    mutable sealed : bool ModPath.Map.t;
    mutable fields : field_index ModPath.Map.t;
    mutable seeded : ModPath.Set.t;
    (* The modules whose resolver [resolver_renamings] has read. *)
  }

  let make_state env =
    { env; current = Global.current_modpath ();
      sealed = ModPath.Map.empty; fields = ModPath.Map.empty; seeded = ModPath.Set.empty }

  (* What reading an implementation gives: a structure whose fields are named
     in [w_inner], the substitution that turns it into the implementation of
     the module read, whether a functor was applied on the way, and the
     resolver of [w_inner]'s implementation. *)
  type walk = {
    w_struct : structure_body;
    w_inner : ModPath.t;
    w_subst : Mod_subst.substitution;
    w_functor : bool;
    w_delta : Mod_subst.delta_resolver;
  }

  (* A [FullStruct] with a signature is a module whose implementation Rocq
     dropped: kernel/mod_declarations.ml [clean_mod_expr] turns the
     [Algebraic] implementation of a module that names a functor's parameter
     ([Module M : S' := X], or [:= G X], in [F (X : S)]) into [FullStruct] when
     [F X] is included, and keeps [mod_type_alg] (kernel/mod_typing.ml's
     comment on #3746).  It is sealed, and the walk cannot read it: row 14. *)
  let own_sealed mb =
    match mod_type_alg mb, mod_expr mb with
    | Some _, (Struct _ | Algebraic _ | FullStruct) -> true
    | _ -> false

  let rec head_of_alg = function
    | MEident mp -> mp
    | MEapply (e, _) | MEwith (e, _) -> head_of_alg e

  let rec head_of_expression = function
    | MENoFunctor e -> head_of_alg e
    | MEMoreFunctor e -> head_of_expression e

  (* The walk of upstream vernac/assumptions.ml at tag V9.2+rc2
     ([fields_of_functor], [lookup_module_in_impl], [fields_of_mp],
     [fields_of_mb], [fields_of_expr], [fields_of_expression]), with these
     changes:
     - a functor's parameter is replaced as kernel/mod_typing.ml
       [translate_apply] does it: by the argument substituted first by the
       enclosing substitution, with the argument's own resolver
       ([discr_resolver], local to mod_typing.ml, written again in
       [bind_argument]) inlined by [Modops.inline_delta_resolver] at level
       [Some max_int] ([Declarations.inline] is [int option]: every
       [Parameter Inline] field of the parameter's signature is expanded);
     - every violated invariant ([assert false], here and in
       [Modops.annotate_module_expression], which [guarded] catches; an
       argument too many or too few, [MEwith], a failed lookup or
       substitution) is row 14;
     - [Module M : T := N] reads [N]'s implementation, not its signature, and
       names its fields in [M] while each reference keeps [N]'s canonical
       name, as [Modops.strengthen_and_subst_module_body] renames, but without
       strengthening: a field with no body stays one (row E24);
     - a module whose parent is sealed is read from the parent's
       implementation, not from the global environment (row 9).
     The kernel functions used here exist with these types on H0, H1 and H1vt
     (fact (b): gs://theorem-build-io/results/BET-2429/facts/bd-H1/bet2429-probe-h1-jzthq-wstkr/,
     facts/bd-H0/bet2429-probe-h0-vfgpl-jjd6m/, facts/bd-H1vt/bet2429-probe-h1vt-ns5v7-6lzpr/). *)
  let rec fields_of_functor bind f subst mp args sign functor_applied =
    match sign with
    | NoFunctor a -> f subst mp args a functor_applied
    | MoreFunctor (mbid, mtb, sign) ->
      match args with
      | [] -> raise Unreadable
      | arg :: args ->
        fields_of_functor bind f (bind subst mbid mtb arg) mp args sign true

  (* The resolver that names the fields of [inner]'s implementation in [mp]
     while each reference keeps its canonical name: [inner]'s resolver with
     [inner] renamed [mp], and [mp] an alias of [inner], as
     [Modops.strengthen_and_subst_module_body] builds it. *)
  let alias_resolver mp inner delta =
    let renamed =
      if Mod_subst.has_root_delta_resolver inner delta then
        Mod_subst.subst_dom_delta_resolver
          (Mod_subst.map_mp inner mp (Mod_subst.empty_delta_resolver mp)) delta
      else Mod_subst.empty_delta_resolver mp
    in
    Mod_subst.add_mp_delta_resolver mp (Mod_subst.mp_of_delta delta inner) renamed

  let guarded f =
    try f () with
    | Unreadable | Not_found | Assert_failure _ -> raise Unreadable
    | e when CErrors.noncritical e -> raise Unreadable

  (* Whether [mb] applies a functor satisfying [sealed_head].  An alias
     [Module M := N] is not an application. *)
  let applies_functor sealed_head mb =
    let rec application = function
      | MENoFunctor (MEapply _) -> true
      | MENoFunctor (MEident _ | MEwith _) -> false
      | MEMoreFunctor e -> application e
    in
    match mod_expr mb with
    | Algebraic e -> application e && sealed_head (head_of_expression e)
    | Abstract | Struct _ | FullStruct -> false

  (* Whether [mp] is sealed or below a sealed module: it or a module above it
     has a signature ([own_sealed]), or it is the result of applying a sealed
     functor ([applies_sealed_functor]).  An open module (the current one or
     one around it) is in the global environment as it is written, so it is
     not. *)
  let rec sealed_of st mp =
    match ModPath.Map.find_opt mp st.sealed with
    | Some sealed -> sealed
    | None ->
      let sealed =
        guarded @@ fun () ->
        match mp with
        | MPfile _ | MPbound _ -> false
        | MPdot (parent, _) ->
          if ModPath.subpath mp st.current then false
          else
            let mb = module_in_impl st mp in
            own_sealed mb || sealed_of st parent || applies_sealed_functor st mb
      in
      st.sealed <- ModPath.Map.add mp sealed st.sealed;
      sealed

  (* Whether [mb] is the result of applying a sealed functor, [Module M := F A]
     (or a functor so defined, [Module G (X : S) := F X]): its fields are
     named in [M] by the functor's signature.  An alias, [Module M := N], is
     not: its fields are [N]'s, under [N]'s canonical names, and a reference
     through it names [N]'s blocks.  Sealing points use the narrower
     [head_seals] head test; reading retains this broad one. *)
  and applies_sealed_functor st mb = applies_functor (sealed_or_alias st) mb

  (* Whether [mp] is sealed ([sealed_of]), or defined by a module expression
     whose head is sealed or such an alias ([Module G := F],
     [Module H (X : S) := F], [Module N := S]).  Reading implementations needs
     this broad test, including modules sealed only by an ancestor. *)
  and sealed_or_alias st mp =
    sealed_of st mp
    || match mp with
       | MPdot _ ->
         (match mod_expr (module_in_impl st mp) with
          | Algebraic e -> sealed_or_alias st (head_of_expression e)
          | Abstract | Struct _ | FullStruct -> false)
       | MPfile _ | MPbound _ -> false

  (* The module body of [mp] as its parent's implementation holds it.  Rocq
     keeps [mod_expr] of a module that [Require] loads, on H1, H0 and H1vt
     (fact (a): gs://theorem-build-io/results/BET-2429/facts/a-H1/bet2429-probe-h1-jl5fl-vdjth/print-assumptions.txt,
     facts/a-H0/bet2429-probe-h0-cq7nz-7hlwx/, facts/a-H1vt/bet2429-probe-h1vt-g858q-v6mw2/),
     so a compiled library's sealed module is read as one of the current file
     (row E12). *)
  and module_in_impl st mp =
    match mp with
    | MPfile _ | MPbound _ -> Environ.lookup_module mp st.env
    | MPdot (parent, label) ->
      if ModPath.subpath parent st.current || not (sealed_of st parent) then
        Environ.lookup_module mp st.env
      else
        match Id.Map.find_opt label (fields_of st parent).modules with
        | Some mb -> mb
        | None -> raise Unreadable

  and fields_of st mp =
    match ModPath.Map.find_opt mp st.fields with
    | Some fields -> fields
    | None ->
      let fields =
        match !reader_failure with
        | Some name when String.equal name (ModPath.to_string mp) ->
          reader_failure := None;
          empty_index
        | _ ->
          guarded @@ fun () ->
          let struc, canonical = implementation_structure st mp in
          let index = index_fields struc in
          let canonical label =
            match canonical label with
            | kn -> Some kn
            | exception (Not_found | Assert_failure _) -> None
            | exception e when CErrors.noncritical e -> None
          in
          { index with mind_canonical = Id.Map.filter_map (fun label _ -> canonical label) index.minds }
      in
      st.fields <- ModPath.Map.add mp fields st.fields;
      fields

  (* The implementation's structure of [mp], its fields named in [mp], and the
     canonical name that the implementation's resolver gives each inductive
     label: the walk's resolver of the structure's own module, then the
     substitution that names the fields in [mp]. *)
  and implementation_structure st mp =
    let mb = module_in_impl st mp in
    let w = fields_of_mb st Mod_subst.empty_subst mp mb [] false in
    let struc, subst =
      if ModPath.equal w.w_inner mp then
        if Mod_subst.is_empty_subst w.w_subst then w.w_struct, w.w_subst
        else Modops.subst_structure w.w_subst mp w.w_struct, w.w_subst
      else
        (* After a functor application the fields are named in the functor's
           body, which declares nothing: they take [mp]'s names, by [mp]'s
           resolver.  Otherwise [mp] is an alias of a module whose fields are
           declarations: they keep their canonical names. *)
        let resolver =
          if w.w_functor then
            let delta = mod_delta mb in
            if Mod_subst.has_root_delta_resolver mp delta then delta
            else Mod_subst.empty_delta_resolver mp
          else alias_resolver mp w.w_inner w.w_delta
        in
        let subst = Mod_subst.join w.w_subst (Mod_subst.map_mp w.w_inner mp resolver) in
        Modops.subst_structure subst w.w_inner w.w_struct, subst
    in
    let canonical label =
      MutInd.canonical
        (Mod_subst.subst_mind subst
           (Mod_subst.mind_of_delta_kn w.w_delta (KerName.make w.w_inner label)))
    in
    struc, canonical

  and fields_of_mb st subst mp mb args functor_applied =
    match mod_expr mb with
    | Algebraic e ->
      fields_of_functor (bind_argument st) (fields_of_expr st) subst mp args
        (Modops.annotate_module_expression e (mod_type mb)) functor_applied
    | Struct (delta, struc) ->
      fields_of_signature st subst mp args
        (Modops.annotate_struct_body struc (mod_type mb)) functor_applied delta
    | FullStruct when Option.has_some (mod_type_alg mb) -> raise Unreadable
    | Abstract | FullStruct ->
      fields_of_signature st subst mp args (mod_type mb) functor_applied (mod_delta mb)

  and fields_of_signature st subst mp args sign functor_applied delta =
    fields_of_functor (bind_argument st)
      (fun subst mp args struc functor_applied ->
         if not (CList.is_empty args) then raise Unreadable;
         { w_struct = struc; w_inner = mp; w_subst = subst;
           w_functor = functor_applied; w_delta = delta })
      subst mp args sign functor_applied

  and fields_of_expr st subst mp args expr functor_applied =
    match expr with
    | MEident mp' ->
      let mp' = Mod_subst.subst_mp subst mp' in
      fields_of_mb st subst mp' (module_in_impl st mp') args functor_applied
    | MEapply (expr, arg) ->
      fields_of_expr st subst mp (Mod_subst.subst_mp subst arg :: args) expr functor_applied
    | MEwith _ -> raise Unreadable

  and bind_argument st subst mbid mtb arg =
    let farg =
      if Mod_subst.is_empty_subst subst then mtb
      else Mod_declarations.subst_modtype Mod_declarations.subst_codom subst (MPbound mbid) mtb
    in
    let arg_mb = module_in_impl st arg in
    let delta =
      match mod_type arg_mb with
      | NoFunctor _ -> mod_delta arg_mb
      | MoreFunctor _ -> Mod_subst.empty_delta_resolver arg
    in
    let delta =
      Modops.inline_delta_resolver (inline_env st arg arg_mb delta farg)
        (Some max_int) arg mbid farg delta
    in
    Mod_subst.join subst (Mod_subst.map_mbid mbid arg delta)

  (* [Modops.inline_delta_resolver] reads the argument's constants in the
     environment it is given: those of a sealed or hidden argument, or of an
     alias of one, are its implementation's. *)
  and inline_env st arg arg_mb delta farg =
    match mod_type arg_mb with
    | NoFunctor _
      when not (CList.is_empty (Mod_subst.inline_of_delta (Some max_int) (mod_delta farg)))
        && sealed_or_alias st arg ->
      Id.Map.fold
        (fun label cb env ->
           Environ.add_constant
             (Mod_subst.constant_of_delta_kn delta (KerName.make arg label)) cb env)
        (fields_of st arg).constants st.env
    | NoFunctor _ | MoreFunctor _ -> st.env

  (** {7 Row 17: an implementation inductive renamed to the signature's} *)

  (* One step of a rewrite of the global names of a term: [mind] gives the
     block that each reference to a block (by [Ind], [Construct], [Case] or
     [Proj]) stands for, [const] the constant that each constant reference
     stands for, and [self] rewrites the subterms.  A term that no name of
     changes is returned physically unchanged. *)
  let rewrite_names ~mind ~const self t =
    match Constr.kind t with
    | Constr.Const (c, u) ->
      let c' = const c in
      if c' == c then t else Constr.mkConstU (c', u)
    | Constr.Ind ((m, i), u) ->
      let m' = mind m in
      if m' == m then t else Constr.mkIndU ((m', i), u)
    | Constr.Construct (((m, i), j), u) ->
      let m' = mind m in
      if m' == m then t else Constr.mkConstructU (((m', i), j), u)
    | Constr.Case (ci, _, _, _, _, _, _) ->
      let t' = Constr.map self t in
      let m = fst ci.Constr.ci_ind in
      let m' = mind m in
      if m' == m then t'
      else begin match Constr.kind t' with
        | Constr.Case (ci, u, pms, p, iv, c, bl) ->
          Constr.mkCase ({ ci with Constr.ci_ind = (m', snd ci.Constr.ci_ind) }, u, pms, p, iv, c, bl)
        | _ -> t'
      end
    | Constr.Proj (p, r, c) ->
      let m = fst (Projection.inductive p) in
      let m' = mind m in
      let c' = self c in
      let p' = if m' == m then p else Projection.map (fun _ -> m') p in
      if p' == p && c' == c then t else Constr.mkProj (p', r, c')
    | _ -> Constr.map self t

  (* [t] with each reference of a block [own] to itself made one to [target]:
     a reference by [own] as its canonical name, or as its user name where
     Rocq's resolver gives it another canonical name (read in [Q]'s
     implementation, the block of [Module Q : T := N] names itself user
     [Q.t], canonical [N.t]).  A user name [Q.t] names the field [t] of [Q],
     so such a reference is to the block itself, whatever canonical name the
     resolver of [Q]'s implementation gives it there.  Every other reference
     is kept. *)
  let rename_self own target =
    let mind m =
      if KerName.equal (MutInd.canonical m) own || KerName.equal (MutInd.user m) own
      then target
      else m
    in
    let rec rename t = rewrite_names ~mind ~const:(fun c -> c) rename t in
    rename

  (* Equality of two declarations' contexts by [eq_term]; binder names are
     not compared, the relevance of a context's declaration is. *)
  let equal_rel_context eq_term ctx1 ctx2 =
    let open Context.Rel.Declaration in
    CList.equal
      (fun d1 d2 ->
         match d1, d2 with
         | LocalAssum (n1, t1), LocalAssum (n2, t2) ->
           Sorts.relevance_equal n1.Context.binder_relevance n2.Context.binder_relevance
           && eq_term t1 t2
         | LocalDef (n1, b1, t1), LocalDef (n2, b2, t2) ->
           Sorts.relevance_equal n1.Context.binder_relevance n2.Context.binder_relevance
           && eq_term b1 b2 && eq_term t1 t2
         | (LocalAssum _ | LocalDef _), _ -> false)
      ctx1 ctx2

  let equal_abstract_context a1 a2 =
    UVars.eq_sizes (UVars.AbstractContext.size a1) (UVars.AbstractContext.size a2)
    && PConstraints.equal
      (UVars.UContext.constraints (UVars.AbstractContext.repr a1))
      (UVars.UContext.constraints (UVars.AbstractContext.repr a2))

  let equal_universes u1 u2 =
    match u1, u2 with
    | Monomorphic, Monomorphic -> true
    | Polymorphic a1, Polymorphic a2 -> equal_abstract_context a1 a2
    | (Monomorphic | Polymorphic _), _ -> false

  let equal_record eq_term r1 r2 =
    match r1, r2 with
    | NotRecord, NotRecord | FakeRecord, FakeRecord -> true
    | PrimRecord p1, PrimRecord p2 ->
      Id.equal p1.id p2.id
      && CArray.equal Id.equal p1.projections p2.projections
      && CArray.equal Sorts.relevance_equal p1.relevances p2.relevances
      && CArray.equal eq_term p1.tys p2.tys
      && p1.has_eta = p2.has_eta
    | (NotRecord | FakeRecord | PrimRecord _), _ -> false

  (* [=] below compares fields of plain data whose OCaml type is not the same
     on every Rocq 9.2 build (this file's [quote_minductive_type] destructures
     [mind_variance] as a pair, the Rocq 9.2+rc2 source declares an array).  On
     two different values it is false; on two equal ones it can be false too
     (a set built in another order), which only keeps the two blocks apart. *)
  let equal_packet eq_term eq_sort p1 p2 =
    Id.equal p1.mind_typename p2.mind_typename
    && CArray.equal Id.equal p1.mind_consnames p2.mind_consnames
    && equal_rel_context eq_term p1.mind_arity_ctxt p2.mind_arity_ctxt
    && eq_term p1.mind_user_arity p2.mind_user_arity
    && eq_sort p1.mind_sort p2.mind_sort
    && Int.equal p1.mind_nrealargs p2.mind_nrealargs
    && Int.equal p1.mind_nrealdecls p2.mind_nrealdecls
    && p1.mind_squashed = p2.mind_squashed
    && CArray.equal
      (fun (ctx1, t1) (ctx2, t2) -> equal_rel_context eq_term ctx1 ctx2 && eq_term t1 t2)
      p1.mind_nf_lc p2.mind_nf_lc
    && CArray.equal eq_term p1.mind_user_lc p2.mind_user_lc
    && CArray.equal Int.equal p1.mind_consnrealargs p2.mind_consnrealargs
    && CArray.equal Int.equal p1.mind_consnrealdecls p2.mind_consnrealdecls
    && equal_record eq_term p1.mind_record p2.mind_record
    && Sorts.relevance_equal p1.mind_relevance p2.mind_relevance

  (* Whether the two whole mutual blocks are equal once each one's references
     to itself are made references to [target] ([rename_self]; their
     constructors name the block, see [mind_user_lc]): names, parameters,
     arities, constructors, universes, variance.  [Some false]: syntactically
     equal ([Constr.equal], [Sorts.equal]).  [Some true]: equal only up to the
     equalities of universe levels in [graph] ([Constr.eq_constr_univs],
     [UGraph.check_eq_sort]; with type-in-type off, so a level equality is one
     of [graph]'s constraints), which the caller must then make the program
     carry.  [None]: not equal.  No conversion.

     Only self-references are renamed, in each block by its own name; every
     other reference is compared by its canonical name as it stands
     ([Constr.equal] compares names by their canonical part).  So a target
     that names the source ([M.t := c : N.t -> M.t]) never equals it: the
     source reads [c : M.t -> M.t], the target keeps [N.t].  Equal blocks are
     then one block under two names, and a term may name either for the
     other. *)
  let equal_blocks graph source_kn source target target_mib =
    let rename_source = rename_self source_kn target
    and rename_target = rename_self (MutInd.canonical target) target in
    let by_levels = ref false in
    let modulo_levels equal =
      match equal () with
      | true -> by_levels := true; true
      | false -> false
      | exception e when CErrors.noncritical e -> false
    in
    let eq_term t1 t2 =
      let t1 = rename_source t1 and t2 = rename_target t2 in
      Constr.equal t1 t2 || modulo_levels (fun () -> Constr.eq_constr_univs graph t1 t2)
    in
    let eq_sort s1 s2 =
      Sorts.equal s1 s2
      || modulo_levels (fun () -> UGraph.check_eq_sort Sorts.Quality.equal graph s1 s2)
    in
    let equal =
      source.mind_finite = target_mib.mind_finite
      && Int.equal source.mind_nparams target_mib.mind_nparams
      && Int.equal source.mind_nparams_rec target_mib.mind_nparams_rec
      && CList.is_empty source.mind_hyps && CList.is_empty target_mib.mind_hyps
      && equal_rel_context eq_term source.mind_params_ctxt target_mib.mind_params_ctxt
      && equal_universes source.mind_universes target_mib.mind_universes
      && source.mind_template = target_mib.mind_template
      && source.mind_variance = target_mib.mind_variance
      && CArray.equal (equal_packet eq_term eq_sort) source.mind_packets target_mib.mind_packets
    in
    if equal then Some !by_levels else None

  (** {7 The rule}

      [resolve_constant] and [resolve_inductive] hold the rule of the rule
      table for a declaration by its canonical name.  Each raises the row-14
      error where a sealed module's implementation cannot be read or lacks a
      field that the signature states, and the row-E14 error where a
      declaration is in neither the environment nor an implementation.
      [renamed_inductive] and [resolver_renamings] find row 17's renamings,
      which [block_renaming] guards; [resolver_renamings] skips a pair whose
      guard it cannot decide. *)

  type constant_resolution =
    | Constant_from_environment
    (** The global environment's declaration: rows 1, 2, 3, 13. *)
    | From_implementation of { impl : constant_body; signature : constant_body }
    (** A constant that a signature states (rows 4-7, 9-11, 15, 16): the
        program gives [impl], and [check_declaration] checks it against
        [signature]. *)
    | Hidden_constant of constant_body
    (** A constant that only an implementation holds (rows 8, 15). *)

  type inductive_resolution =
    | Inductive_from_environment
    (** The global environment's block: rows 1, 2, 3, 13, and a block that a
        signature states (row 12). *)
    | Hidden_inductive of mutual_inductive_body
    (** A block that only an implementation holds (rows 8, 15). *)

  let resolve_constant st kn =
    let in_env = Environ.mem_constant (Constant.make1 kn) st.env in
    match sealed_of st (KerName.modpath kn) with
    | exception Unreadable -> if in_env then unreadable kn else absent kn
    | false -> if in_env then Constant_from_environment else absent kn
    | true ->
      match fields_of st (KerName.modpath kn) with
      | exception Unreadable -> unreadable kn
      | fields ->
        match Id.Map.find_opt (KerName.label kn) fields.constants, in_env with
        | Some impl, true ->
          From_implementation
            { impl; signature = Environ.lookup_constant (Constant.make1 kn) st.env }
        | Some impl, false -> Hidden_constant impl
        | None, true -> unreadable kn
        | None, false -> absent kn

  let resolve_inductive st kn =
    let in_env = Environ.mem_mind (MutInd.make1 kn) st.env in
    match sealed_of st (KerName.modpath kn) with
    | exception Unreadable -> if in_env then unreadable kn else absent kn
    | false -> if in_env then Inductive_from_environment else absent kn
    | true when in_env -> Inductive_from_environment
    | true ->
      match fields_of st (KerName.modpath kn) with
      | exception Unreadable -> unreadable kn
      | fields ->
        match Id.Map.find_opt (KerName.label kn) fields.minds with
        | Some mib -> Hidden_inductive mib
        | None -> absent kn

  (* The block the program gives the canonical name [kn]. *)
  let inductive_body st kn =
    match resolve_inductive st kn with
    | Hidden_inductive mib -> mib
    | Inductive_from_environment -> Environ.lookup_mind (MutInd.make1 kn) st.env

  (* The universe levels that a block's terms name, its arities and sorts
     included: those that [equal_blocks] compares. *)
  let block_levels mib =
    Array.fold_left
      (fun levels p ->
         Univ.Level.Set.union (Vars.universes_of_constr p.mind_user_arity)
           (Univ.Universe.levels ~init:levels (Sorts.univ_of_sort p.mind_sort)))
      (universes_of_mib mib) mib.mind_packets

  (* Row 17's guard: whether the program may take the block [kn] for
     [target], a block that a sealed module's signature states
     ([stated_block]), which the global environment holds or a hidden sealed
     module's implementation does ([inductive_body]).  [Some levels]: the two
     blocks are equal ([equal_blocks]), and [levels] are the universe levels
     the program must keep so that it carries the level equalities the
     equality relies on (both blocks' levels; none when the blocks are
     syntactically equal).  [None]: unequal (row 18). *)
  let block_renaming st kn target =
    let source = inductive_body st kn
    and target_mib = inductive_body st (MutInd.canonical target) in
    match
      equal_blocks (UGraph.set_type_in_type false (Environ.universes st.env))
        kn source target target_mib
    with
    | None -> None
    | Some false -> Some Univ.Level.Set.empty
    | Some true -> Some (Univ.Level.Set.union (block_levels source) (block_levels target_mib))

  (* Whether the head [mp] of a functor applied at [application] seals that
     application: the head has its own signature, applies or aliases such a
     head, or lies below a sealed module that does not enclose
     [application].  Outside a sealed [S], [S.G] has [S]'s declared type, so
     its application is a sealing point; inside [S], the same [G] is read as
     written and its application is not.  A sealed ancestor is one with its
     own signature or the result of a functor head that seals that ancestor's
     own position ([seals_at]).  Reading still uses the broader [sealed_of]. *)
  let rec head_seals st ~application mp =
    let mb = module_in_impl st mp in
    own_sealed mb
    || sealed_ancestor_outside st ~application mp
    || match mod_expr mb with
       | Algebraic e -> head_seals st ~application (head_of_expression e)
       | Abstract | Struct _ | FullStruct -> false

  (* [mb] at [mp] seals its own position: it has its own signature, or it
     applies a head that seals [mp].  [sealing_point] adds one more test:
     [mb]'s resolver maps [mp] to itself.  [sealed_ancestor_outside] does not
     add it. *)
  and seals_at st mp mb =
    own_sealed mb || applies_functor (head_seals st ~application:mp) mb

  (* Whether an ancestor of [mp] that does not enclose [application] seals its
     own position.  Each module above an ancestor that encloses [application]
     encloses it too ([ModPath.subpath]), so the walk stops at the first such
     ancestor. *)
  and sealed_ancestor_outside st ~application mp =
    match mp with
    | MPdot (parent, _) when not (ModPath.subpath parent application) ->
      (try seals_at st parent (module_in_impl st parent)
       with e when CErrors.noncritical e -> false)
      || sealed_ancestor_outside st ~application parent
    | MPdot _ | MPfile _ | MPbound _ -> false

  (* The nearest sealing point around [mp], itself included.  A strengthened
     submodule retains its declared type but its resolver maps its path to
     the original module: [Include N] makes [P.Sub] an alias of [N.Sub], not
     a new sealing point.  Reading still uses [sealed_of]. *)
  let sealing_point st mp =
    let is_sealing_point mp =
      try
        let mb = module_in_impl st mp in
        ModPath.equal (Mod_subst.mp_of_delta (mod_delta mb) mp) mp
        && seals_at st mp mb
      with e when CErrors.noncritical e -> false
    in
    let rec nearest mp =
      match mp with
      | MPdot (parent, _) -> if is_sealing_point mp then Some mp else nearest parent
      | MPfile _ | MPbound _ -> None
    in
    nearest mp

  (* Whether a sealed module's signature states the block [kn] under a name of
     its own: the signature of the sealing point around [kn]'s module
     ([sealing_point]) holds the block, which the global environment then
     holds too, or an outer signature hides ([Module Q : T := N] inside
     [Module M : T'] where [T'] states no [Q]); and that signature's resolver
     gives [kn] no other canonical name.  [Module M : T with Module X := N]
     states [M.X.t] as [N.t], so a client outside [M] names [M.X.t] with the
     canonical name [N.t] too: such a block is not stated under a name of its
     own. *)
  let stated_block st kn =
    match sealing_point st (KerName.modpath kn) with
    | None -> false
    | Some sp ->
      let rec path_below mp path =
        if ModPath.equal mp sp then Some path
        else match mp with
          | MPdot (parent, label) -> path_below parent (label :: path)
          | MPfile _ | MPbound _ -> None
      in
      let rec holds sign path =
        match sign, path with
        | NoFunctor struc, [] ->
          List.exists
            (fun (label, field) ->
               Id.equal label (KerName.label kn)
               && (match field with SFBmind _ -> true | _ -> false))
            struc
        | NoFunctor struc, label :: path ->
          List.exists
            (fun (label', field) ->
               Id.equal label label'
               && (match field with SFBmodule mb -> holds (mod_type mb) path | _ -> false))
            struc
        | MoreFunctor _, _ -> false
      in
      try
        let mb = module_in_impl st sp in
        (match path_below (KerName.modpath kn) [] with
         | Some path -> holds (mod_type mb) path
         | None -> false)
        && KerName.equal (MutInd.canonical (Mod_subst.mind_of_delta_kn (mod_delta mb) kn)) kn
      with e when CErrors.noncritical e -> false

  (* Row 17: inside a sealed module's implementation, Rocq's resolver equates
     a block [N.t] with the block [M.t] that the signature states, and a body
     may name either.  Where the two blocks pass [block_renaming], the program
     reads such a reference as [M.t]:
     - [renamed_inductive]: a reference that carries the user name [M.t] and
       the canonical name [N.t] (module substitution and [Include] name it so
       in [M]'s implementation) is [M.t], wherever the walk meets it
       ([View.walk]).  Such a reference exists only in a term typed inside
       the sealing point around [M.t], where Rocq equates the two names
       through that implementation's resolver: every term outside it names
       [M.t] through the signature, whose resolver gives [M.t] its own
       canonical name ([stated_block]), so no outside term carries the pair.
     - [resolver_renamings]: the canonical name [N.t] that the resolver of
       each walked sealed module [M]'s implementation gives an inductive
       label [t] that a signature states as [M.t], for a body that names
       [N.t] by its own path ([Include N] then [Definition g := N.f]), where
       no reference carries the user name [M.t].
     A reference by its own path is renamed in the region of its renaming
     only ([region_of_target]), which also gets renamed copies of the
     declarations outside it that it reaches and that name [N.t]
     ([View.apply_renamings]); both triggers record their pairs there.
     Unequal blocks (row 18): nothing is renamed or copied. *)
  let renamed_inductive st mind =
    let kn = MutInd.canonical mind and user = MutInd.user mind in
    if KerName.equal user kn || not (stated_block st user) then None
    else
      let target = MutInd.make1 user in
      Option.map (fun levels -> (target, levels)) (block_renaming st kn target)

  (* The renamings [(N.t, M.t, levels)] that the resolvers of the walked sealed
     modules not yet read record, except the pairs [known] holds; each module
     is read once. *)
  let resolver_renamings ~known st =
    let rec read found =
      let unread = ModPath.Map.filter (fun mp _ -> not (ModPath.Set.mem mp st.seeded)) st.fields in
      if ModPath.Map.is_empty unread then found
      else
        read
          (ModPath.Map.fold
             (fun mp fields found ->
                st.seeded <- ModPath.Set.add mp st.seeded;
                if not (try sealed_of st mp with Unreadable -> false) then found
                else
                  Id.Map.fold
                    (fun label kn found ->
                       let target_kn = KerName.make mp label in
                       let target = MutInd.make1 target_kn in
                       if KerName.equal kn target_kn || known kn target
                          || not (stated_block st target_kn) then found
                       else
                         match block_renaming st kn target with
                         | Some levels -> (kn, target, levels) :: found
                         | None -> found
                         | exception e when CErrors.noncritical e -> found)
                    fields.mind_canonical found)
             unread found)
    in
    read []

  (* The region of a renaming to [target]: the sealing point around the
     target's own module ([sealing_point]), where Rocq's resolver equates the
     two blocks, or the target's module where none is.  For
     [Module Inner := N] inside [Module P : PT], [P.Inner.t] lies in [Inner],
     an alias and no sealing point: the region is [P]. *)
  let region_of_target st target =
    let own = KerName.modpath (MutInd.user target) in
    Option.default own (sealing_point st own)

  (** {7 Reserved names} *)

  (* The suffix of a check declaration's name. *)
  let check_suffix = "sig"

  (* [<label>@<suffix>] in [kn]'s module: a check declaration ([suffix] is
     [check_suffix]) or a renamed copy ([suffix] is the region's module path,
     which holds a [.], so a copy's label never ends in [@sig]; a copy of a
     copy adds [@<region>] again).  [@] is no character of a Rocq identifier
     ([Id.of_string] refuses it, [Id.of_string_soft] does not), so no user
     declaration has such a name, and the label of every reserved name holds
     an [@]. *)
  let reserved_name kn suffix =
    KerName.make (KerName.modpath kn)
      (Id.of_string_soft (Id.to_string (KerName.label kn) ^ "@" ^ suffix))

  (* The label that [MetaRocq SafeCheck Bodyless] and [MetaRocq SafeCheck
     Program] list a declaration under, the decoder of [reserved_name]:
     [None] for a check declaration, which is no declaration of the user's
     program; for a renamed copy, its original's label, cut at the first [@];
     every other label is [label] itself, physically. *)
  let listed_label label =
    match String.index_opt label '@' with
    | None -> Some label
    | Some _ when CString.is_suffix ("@" ^ check_suffix) label -> None
    | Some cut -> Some (String.sub label 0 cut)

  (** {7 The check declarations} *)

  let check_name kn = reserved_name kn check_suffix

  (* The type, body, relevance and universes of [kn]'s check declaration:
     - the signature gives no body, or a [Qed] one (as [Subtyping] reads it):
       [<signature's type> := kn];
     - a transparent body [b]:
       [forall P : <signature's type> -> Prop, P b -> P kn := fun P p => p];
     - universe-polymorphic: the signature's universe context, [kn] at that
       context's bound instance. *)
  let check_declaration kn impl signature =
    let instance =
      match signature.const_universes, impl.const_universes with
      | Monomorphic, Monomorphic -> UVars.Instance.empty
      | Polymorphic sig_ctx, Polymorphic impl_ctx ->
        if UVars.eq_sizes (UVars.AbstractContext.size sig_ctx) (UVars.AbstractContext.size impl_ctx)
        then UVars.make_abstract_instance sig_ctx
        else universe_mismatch kn
      | (Monomorphic | Polymorphic _), _ -> universe_mismatch kn
    in
    let constant = Constr.mkConstU (Constant.make1 kn, instance) in
    match signature.const_body with
    | Def b ->
      let predicate =
        Constr.mkProd (Context.make_annot Anonymous signature.const_relevance,
                       signature.const_type, Constr.mkProp)
      in
      let p = Context.nameR (Id.of_string "P") in
      let h = Context.nameR (Id.of_string "p") in
      let ty =
        Constr.mkProd (p, predicate,
                       Constr.mkProd (h, Constr.mkApp (Constr.mkRel 1, [| b |]),
                                      Constr.mkApp (Constr.mkRel 2, [| constant |])))
      in
      let body =
        Constr.mkLambda (p, predicate,
                         Constr.mkLambda (h, Constr.mkApp (Constr.mkRel 1, [| b |]), Constr.mkRel 1))
      in
      ty, body, Sorts.Relevant, signature.const_universes
    | Undef _ | OpaqueDef _ | Primitive _ | Symbol _ ->
      signature.const_type, constant, signature.const_relevance, signature.const_universes
end

(** {6 Preparing a program in the implementation view}

    [View.prepare] runs before anything is quoted: [walk] resolves every
    declaration a term to be quoted reaches and makes the environment the
    quotation reads; [apply_renamings] applies row 17's renamings inside their
    regions and makes the renamed copies. *)
module View =
struct
  (* Test hook of [MetaRocq Test SafeCheck Renamings]: one report per
     reference decision, per target added to a region, and per copy made.
     For multi-target sources it also reports the declarations reaching a
     copy, their owners and deepest targets, and each first-owner veto that
     passes.  The test command asserts expected normalized lines. *)
  let trace : (Pp.t -> unit) option ref = ref None

  let report line = match !trace with Some f -> f (line ()) | None -> ()

  (* A constant of the program that SafeCheck checks in the implementation
     view: its declaration (as the quoting environment holds it, each name in
     its terms canonical), the body the program gives it (its [Def], or with
     [~bypass:true] its opaque proof), and for a constant that a signature
     states, the signature's declaration that its check declaration uses. *)
  type prepared_constant = {
    pc_decl : constant_body;
    pc_body : Constr.t option;
    pc_signature : constant_body option;
  }

  type program = {
    env : Environ.env;
    (* The one environment every term of the program is quoted over. *)
    root : Constr.t;
    mutable constants : prepared_constant KerName.Map.t;
    levels : Univ.Level.Set.t;
    (* The universe levels of the blocks of each row-17 renaming that holds
       only up to level equalities ([Implementation.block_renaming]): the
       program keeps them, so it carries the constraints that make them
       equal. *)
  }

  (* [f] applied to a constant's type and [Def] body, physically the same
     declaration where [f] changes neither. *)
  let map_constant_terms f cb =
    let const_type = f cb.const_type in
    let const_body =
      match cb.const_body with
      | Def b -> let b' = f b in if b' == b then cb.const_body else Def b'
      | Undef _ | OpaqueDef _ | Primitive _ | Symbol _ -> cb.const_body
    in
    if const_type == cb.const_type && const_body == cb.const_body then cb
    else { cb with const_type; const_body }

  (* [f] applied to each term of an inductive block, physically the same block
     where [f] changes no term. *)
  let map_mind_terms f mib =
    let map_context ctx = Context.Rel.map f ctx in
    let map_packet p =
      let mind_arity_ctxt = map_context p.mind_arity_ctxt in
      let mind_user_arity = f p.mind_user_arity in
      let mind_nf_lc =
        CArray.Smart.map
          (fun ((ctx, t) as lc) ->
             let ctx' = map_context ctx and t' = f t in
             if ctx' == ctx && t' == t then lc else (ctx', t'))
          p.mind_nf_lc
      in
      let mind_user_lc = CArray.Smart.map f p.mind_user_lc in
      let mind_record =
        match p.mind_record with
        | PrimRecord r ->
          let tys = CArray.Smart.map f r.tys in
          if tys == r.tys then p.mind_record else PrimRecord { r with tys }
        | NotRecord | FakeRecord -> p.mind_record
      in
      if mind_arity_ctxt == p.mind_arity_ctxt && mind_user_arity == p.mind_user_arity
         && mind_nf_lc == p.mind_nf_lc && mind_user_lc == p.mind_user_lc
         && mind_record == p.mind_record
      then p
      else { p with mind_arity_ctxt; mind_user_arity; mind_nf_lc; mind_user_lc; mind_record }
    in
    let mind_params_ctxt = map_context mib.mind_params_ctxt in
    let mind_packets = CArray.Smart.map map_packet mib.mind_packets in
    if mind_params_ctxt == mib.mind_params_ctxt && mind_packets == mib.mind_packets then mib
    else { mib with mind_params_ctxt; mind_packets }

  (* [env] with [decl] under [kn].  The program quotes a symbol as an axiom
     (see [quote_term_rec]), and an environment refuses a symbol where rewrite
     rules are not allowed: the kernel gets the axiom. *)
  let add_kernel_constant kn decl env =
    let decl =
      match decl.const_body with
      | Symbol _ -> { decl with const_body = Undef None }
      | Undef _ | Def _ | OpaqueDef _ | Primitive _ -> decl
    in
    Environ.add_constant (Constant.make1 kn) decl env

  (* What [walk] gives [apply_renamings]: the program with each reference
     renamed as [walk] decides, before the renamings by region. *)
  type walked = {
    wk_program : program;
    wk_constant_order : KerName.t list;
    (* The walk's processing order of its constants: a copy's first constant
       requester must be decided in that same order, not by the ordering of
       kernel names in a map. *)
    wk_hidden_blocks : mutual_inductive_body KerName.Map.t;
    wk_regions : MutInd.t list KerName.Map.t ModPath.Map.t;
    (* region -> canonical name of [N.t] -> each target, in the order the
       walk records them *)
  }

  (* The first phase: from [trm], every declaration that a term to be quoted
     reaches, each by [Implementation.resolve_constant] and
     [Implementation.resolve_inductive], the terms the quotation then quotes,
     and the environment it reads.

     The quotation reads declarations through the kernel ([Retyping],
     [Reduction.whd_all], [Inductive.check_fix], [CaseCompat], template
     instances), which looks them up in the [Environ.env] it is given, by the
     user part of each name ([Cmap_env], [Mindmap_env]).  An [Environ.env] is
     immutable and the quotation passes snapshots of it down, so it must be
     complete before the first term is quoted.  This walk makes it so:
     - each term that the quotation will quote (the root, each declaration's
       type and body, each check declaration's type and body, each inductive's
       terms) is first walked here, with each name made the name the program
       gives it ([norm]): its canonical name, or the block that its user name
       stands for (row 17, [Implementation.renamed_inductive]).  A sealed
       constant's implementation names a field by a user name whose global
       declaration is the signature's ([Include N] inside [Module M : T]
       names [N.t] as user [M.t], canonical [N.t], fact (d): names.txt in
       gs://theorem-build-io/results/BET-2429/facts/bd-H1/bet2429-probe-h1-jzthq-wstkr/),
       so the kernel must not read a user part that differs from the
       canonical one;
     - each canonical name met is resolved, and its declaration walked in its
       turn, until no new name is met;
     - the environment holds, under each canonical name, the declaration the
       program gives that name: the implementation's for a sealed constant,
       the signature's for an inductive that a signature states, each hidden
       declaration (none of which the global environment holds, so none
       replaces one), and each declaration whose terms [norm] changed.
     So every name in a term the quotation quotes, and every name the kernel
     meets while it reads one (in a body it unfolds, or an inductive's
     constructor types), is a canonical name walked here, which the
     environment answers as the program does.

     The walk also records row 17's renamings, each under its region
     ([Implementation.region_of_target]), and the levels the program must
     keep for them. *)
  let walk ~bypass ~opaque_access env trm =
    let st = Implementation.make_state env in
    let quoting_env = ref env in
    let constants = ref KerName.Map.empty in
    let constant_order = ref [] in
    let hidden_blocks = ref KerName.Map.empty in
    let regions = ref ModPath.Map.empty in
    let seen_constants = ref KerName.Set.empty in
    let seen_minds = ref KerName.Set.empty in
    let pending = ref [] in
    let levels = ref Univ.Level.Set.empty in
    let note_constant kn =
      if not (KerName.Set.mem kn !seen_constants) then begin
        seen_constants := KerName.Set.add kn !seen_constants;
        pending := `Constant kn :: !pending
      end
    in
    let note_block kn =
      if not (KerName.Set.mem kn !seen_minds) then begin
        seen_minds := KerName.Set.add kn !seen_minds;
        pending := `Block kn :: !pending
      end
    in
    let known kn target =
      let region = Implementation.region_of_target st target in
      match ModPath.Map.find_opt region !regions with
      | None -> false
      | Some renames ->
        match KerName.Map.find_opt kn renames with
        | None -> false
        | Some targets ->
          List.exists
            (fun t -> KerName.equal (MutInd.canonical t) (MutInd.canonical target))
            targets
    in
    (* Row 17: the renaming of [kn] to [target] in its region, after the
       region's earlier targets for [kn] (row 26).  A renaming that
       holds only up to level equalities keeps the levels of both blocks in
       the program: [quote_ugraph ~kept] restricts the program's universes to
       the levels it keeps, and [UGraph.constraints_for ~kept] then gives the
       constraints among them that make the levels equal, which SafeCheck
       checks with the rest of the program's universes; a level equality the
       program did not carry would be a hidden assumption
       (dispatch://BET-2429/comment/6956bf3a-c31f-4340-95b0-330eb7e35015). *)
    let record_rename kn target block_levels =
      if not (known kn target) then begin
        let region = Implementation.region_of_target st target in
        let renames = Option.default KerName.Map.empty (ModPath.Map.find_opt region !regions) in
        let targets = Option.default [] (KerName.Map.find_opt kn renames) in
        regions := ModPath.Map.add region (KerName.Map.add kn (targets @ [target]) renames) !regions;
        report (fun () ->
            Pp.(str "region " ++ ModPath.print region ++ str " renames "
                ++ KerName.print kn ++ str " to " ++ KerName.print (MutInd.canonical target)));
        levels := Univ.Level.Set.union block_levels !levels
      end;
      note_block (MutInd.canonical target)
    in
    (* A reference to a block, as the program gives it: one that carries the
       user name of a block [M.t] that a sealed module's signature states is
       [M.t] where [Implementation.renamed_inductive] accepts the pair (its
       renaming is also recorded in its region, for the copies a reference by
       [N.t]'s own path needs there); every other reference is its canonical
       name.  Decided once per pair of user and canonical names. *)
    let renamed = ref KerName.Map.empty in
    let program_mind mind =
      let kn = MutInd.canonical mind and user = MutInd.user mind in
      if KerName.equal user kn then begin note_block kn; mind end
      else
        let by_canonical = Option.default KerName.Map.empty (KerName.Map.find_opt user !renamed) in
        match KerName.Map.find_opt kn by_canonical with
        | Some m -> m
        | None ->
          let m =
            match Implementation.renamed_inductive st mind with
            | Some (target, block_levels) -> record_rename kn target block_levels; target
            | None -> note_block kn; MutInd.canonize mind
          in
          report (fun () ->
              Pp.(str "reference " ++ KerName.print user ++ str " (canonical "
                  ++ KerName.print kn ++ str "): the program names "
                  ++ KerName.print (MutInd.canonical m)));
          renamed := KerName.Map.add user (KerName.Map.add kn m by_canonical) !renamed;
          m
    in
    let norm =
      memoize_constr
        (Implementation.rewrite_names ~mind:program_mind
           ~const:(fun c -> note_constant (Constant.canonical c); Constant.canonize c))
    in
    let norm_constant ~read_opaque cb =
      let decl = map_constant_terms norm cb in
      let body =
        match decl.const_body with
        | Def b -> Some b
        | OpaqueDef lc when read_opaque -> Some (norm (force_opaque_proof opaque_access lc))
        | Undef _ | OpaqueDef _ | Primitive _ | Symbol _ -> None
      in
      decl, body
    in
    let process_constant kn =
      constant_order := kn :: !constant_order;
      let resolution = Implementation.resolve_constant st kn in
      let cb, signature =
        match resolution with
        | Implementation.From_implementation { impl; signature } -> impl, Some signature
        | Implementation.Hidden_constant cb -> cb, None
        | Implementation.Constant_from_environment ->
          Environ.lookup_constant (Constant.make1 kn) env, None
      in
      let decl, body = norm_constant ~read_opaque:bypass cb in
      let signature = Option.map (fun s -> fst (norm_constant ~read_opaque:false s)) signature in
      (match resolution with
       | Implementation.Constant_from_environment when decl == cb -> ()
       | Implementation.Constant_from_environment | Implementation.From_implementation _
       | Implementation.Hidden_constant _ -> quoting_env := add_kernel_constant kn decl !quoting_env);
      constants :=
        KerName.Map.add kn { pc_decl = decl; pc_body = body; pc_signature = signature } !constants
    in
    let process_block kn =
      match Implementation.resolve_inductive st kn with
      | Implementation.Hidden_inductive mib ->
        let mib = map_mind_terms norm mib in
        hidden_blocks := KerName.Map.add kn mib !hidden_blocks;
        quoting_env := Environ.add_mind (MutInd.make1 kn) mib !quoting_env
      | Implementation.Inductive_from_environment ->
        let mib = Environ.lookup_mind (MutInd.make1 kn) env in
        let mib' = map_mind_terms norm mib in
        if mib' != mib then
          quoting_env := Environ.add_mind (MutInd.make1 kn) mib' !quoting_env
    in
    let root = norm trm in
    let rec drain () =
      match !pending with
      | [] -> ()
      | item :: rest ->
        pending := rest;
        (match item with
         | `Constant kn -> process_constant kn
         | `Block kn -> process_block kn);
        drain ()
    in
    (* The walk reads the resolver of each sealed module it walked
       ([Implementation.resolver_renamings]); a renaming it finds can reach a
       block not walked yet, so the two alternate until neither finds more. *)
    let rec saturate () =
      drain ();
      List.iter (fun (kn, target, block_levels) -> record_rename kn target block_levels)
        (Implementation.resolver_renamings ~known st);
      if not (CList.is_empty !pending) then saturate ()
    in
    saturate ();
    { wk_program = { env = !quoting_env; root; constants = !constants; levels = !levels };
      wk_constant_order = List.rev !constant_order;
      wk_hidden_blocks = !hidden_blocks; wk_regions = !regions }

  let two_targets renames source =
    match KerName.Map.find_opt source renames with
    | Some (_ :: _ :: _) -> true
    | Some _ | None -> false

  let has_two_targets renames = KerName.Map.exists (fun source _ -> two_targets renames source) renames

  (* The visitor uses exactly the reference kinds that rewriting uses, and
     returns each term unchanged.  Each shared subterm is visited once. *)
  let iter_names ~mind ~const terms =
    let visit = memoize_constr
        (Implementation.rewrite_names
           ~mind:(fun m -> mind (MutInd.canonical m); m)
           ~const:(fun c -> const (Constant.canonical c); c))
    in
    List.iter (fun t -> ignore (visit t)) terms

  let constant_terms pc = pc.pc_decl.const_type :: Option.List.cons pc.pc_body []

  let mind_terms mib =
    let terms = ref [] in
    ignore (map_mind_terms (fun t -> terms := t :: !terms; t) mib);
    !terms

  type deepest_target = No_target | Unique of KerName.t | Tie of KerName.t * KerName.t

  (* Enclosing module paths form a chain.  Different targets in the same
     deepest module tie; a target in a stricter submodule supersedes a tie. *)
  let deepest_target owner targets =
    let selected = function No_target -> None | Unique t | Tie (t, _) -> Some t in
    List.fold_left
      (fun deepest target ->
         let target = MutInd.canonical target in
         let mp = KerName.modpath target in
         if not (ModPath.subpath mp owner) then deepest
         else match selected deepest with
           | None -> Unique target
           | Some old when ModPath.equal mp (KerName.modpath old) ->
             if KerName.equal target old then deepest else Tie (old, target)
           | Some old when ModPath.subpath (KerName.modpath old) mp -> Unique target
           | Some _ -> deepest)
      No_target targets

  let pr_deepest = function
    | No_target -> Pp.str "none"
    | Unique target -> KerName.print target
    | Tie (a, b) -> Pp.(str "tie between " ++ KerName.print a ++ str " and " ++ KerName.print b)

  let agrees proposed = function
    | Unique target -> KerName.equal proposed target
    | No_target | Tie _ -> false

  let refuse_rewrite kn owner source proposed deepest =
    CErrors.user_err
      Pp.(str "SafeCheck's quoter would rewrite " ++ KerName.print kn
          ++ str " (owner " ++ ModPath.print owner ++ str ") from " ++ KerName.print source
          ++ str " to " ++ KerName.print proposed ++ str "; deepest enclosing target: "
          ++ pr_deepest deepest ++ str ".")

  let refuse_copy_reuse kn owner source recorded deepest =
    CErrors.user_err
      Pp.(str "SafeCheck's quoter would reuse the copy of " ++ KerName.print kn
          ++ str " made for " ++ KerName.print recorded ++ str " for "
          ++ pr_deepest deepest ++ str ". Owner: " ++ ModPath.print owner
          ++ str "; source: " ++ KerName.print source ++ str ".")

  (* One veto for both in-place proposals and copies: never choose a different
     target to repair a proposal.  No enclosing target and a same-depth tie
     both refuse.  A copy's owners are its requesting region declarations:
     the outside original's module does not determine which sealed view is
     requested.  The first owner must pass this veto; later owners must
     agree with the copy's recorded provenance, even after its text no longer
     names the source. *)
  let check_proposal kn owner source proposed targets =
    let deepest = deepest_target owner targets in
    if not (agrees proposed deepest) then refuse_rewrite kn owner source proposed deepest;
    deepest

  let check_in_place kn renames terms =
    if has_two_targets renames then
      iter_names terms ~const:(fun _ -> ())
        ~mind:(fun source ->
            match KerName.Map.find_opt source renames with
            | Some (proposed :: _ :: _ as targets) ->
              ignore (check_proposal kn (KerName.modpath kn) source (MutInd.canonical proposed) targets)
            | Some _ | None -> ())

  (* Provenance records original source -> actual targets, not the rewritten
     text.  Sets preserve conflicting dependencies instead of dropping one. *)
  type provenance = KerName.Set.t KerName.Map.t

  let merge_provenance a b =
    KerName.Map.union (fun _ x y -> Some (KerName.Set.union x y)) a b

  type made_copy = {
    copy_region : ModPath.t;
    copy_original : KerName.t;
    copy_provenance : provenance;
  }

  let blocks_involved origins renames before after inherited =
    let involved = ref inherited in
    iter_names before ~const:(fun _ -> ())
      ~mind:(fun source ->
          match KerName.Map.find_opt source renames with
          | Some (target :: _ :: _) ->
            let targets = Option.default KerName.Set.empty (KerName.Map.find_opt source !involved) in
            involved := KerName.Map.add source (KerName.Set.add (MutInd.canonical target) targets) !involved
          | Some _ | None -> ());
    iter_names after ~mind:(fun _ -> ())
      ~const:(fun c ->
          match KerName.Map.find_opt c origins with
          | Some p -> involved := merge_provenance !involved p
          | None -> ());
    !involved

  let check_copy_reuse ~region_of made requesters =
    let used = ref KerName.Map.empty in
    List.iter
      (fun (requester, terms) ->
         match region_of (KerName.modpath requester) with
         | None -> ()
         | Some (region, renames) when has_two_targets renames ->
           let reached = ref KerName.Set.empty in
           iter_names terms ~mind:(fun _ -> ())
             ~const:(fun c ->
                 match KerName.Map.find_opt c made with
                 | Some copy when ModPath.equal copy.copy_region region ->
                   reached := KerName.Set.add c !reached
                 | Some _ | None -> ());
           KerName.Set.iter
             (fun name ->
                let copy = KerName.Map.find name made in
                let owner = KerName.modpath requester in
                report (fun () -> Pp.(KerName.print requester ++ str " reaches " ++ KerName.print name));
                KerName.Map.iter
                  (fun source proposals ->
                     match KerName.Map.find_opt source renames with
                     | Some (_ :: _ :: _ as targets) ->
                       let deepest = deepest_target owner targets in
                       KerName.Set.iter
                         (fun proposed ->
                            report (fun () ->
                                Pp.(str "owner " ++ ModPath.print owner ++ str " for "
                                    ++ KerName.print source ++ str " in " ++ KerName.print name
                                    ++ str "; deepest target: " ++ pr_deepest deepest));
                            if KerName.Map.mem name !used then begin
                              if not (agrees proposed deepest) then
                                refuse_copy_reuse copy.copy_original owner source proposed deepest
                            end else begin
                              ignore (check_proposal copy.copy_original owner source proposed targets);
                              report (fun () -> Pp.(str "copy veto passed for owner " ++ ModPath.print owner))
                            end)
                         proposals
                     | Some _ | None -> ())
                  copy.copy_provenance;
                used := KerName.Map.add name () !used)
             !reached
         | Some _ -> ())
      requesters

  (* The second phase: row 17's renamings by region, for the references that
     name [N.t] by its own path (the walk has already given each reference
     that carries a user name the block it stands for), inside each region
     only, since Rocq's sealing keeps [M.t] and [N.t] apart for every other
     client (dispatch://BET-2429/comment/063c6520-381c-46ea-a7cb-47ffb380429f).

     A constant or hidden block is in region [P] when [P] is the innermost
     region around its canonical module path; it is rewritten with [P]'s
     renamings and those of every region around [P], the innermost winning,
     except an outer renaming of a block that lies in [P] (inside [Q] of
     [Module M : T. Module Q : T := N. Include Q. End M.], [M.Q.t] is [Q]'s
     own block, which [M]'s renaming of [M.Q.t] to [M.t] does not reach),
     and its references to the constants that [P] copies.  [P] copies a
     constant that is not in [P] (another region's constant included, and
     one of a region inside [P]) when [P]'s rewrite changes the constant's
     final form: its type or body names a block that [P] renames, or a
     constant that [P] copies.  The copy is that final form rewritten for
     [P], named [<label>@<P>] ([Implementation.reserved_name]); a copy of a
     sealed constant gets its signature rewritten for [P], and so its own
     check declaration.  Final forms are made on demand, so a chain of
     sealings ([Q := F N], then [M := F Q], or [Q] inside [M]) copies [Q]'s
     constants from their form with [Q]'s own renamings and copies.  Every
     other declaration keeps the constant and [N.t] as they are; where
     nothing but [M]'s implementation reaches a declaration that names
     [N.t], only its copy is in the program, so the program holds no [N.t].
     Each declaration this phase rewrites or makes goes into the environment
     under its name, and it makes no name the walk did not resolve, so the
     environment stays complete.

     Limits, each recorded beside row 18 (SafeCheck refuses rows 20, 22, 24,
     25 and 26, and lists row 23's fields with no body):
     - inductive blocks are never copied (row 20): a block outside every
       region that names a renamed block (a second inductive of [N] whose
       constructor takes an [N.t]) keeps naming [N.t], so a region body that
       gives it an [M.t] is refused by SafeCheck's typing;
     - a cycle between a signature's inductive and an implementation's
       constant (row 22: the signature's [M.t] names [M.x], whose
       implementation names [M.t]) puts one of them in the program before the
       declaration it names, which SafeCheck refuses;
     - a module of a functor's body with no signature of its own,
       [Module M := G X] with [G] sealed, loses its implementation when the
       functor's application is included ([Include F B]): Rocq's
       [clean_mod_expr] leaves [FullStruct] with no signature, the shape of
       an ordinary [Module M. ... End M] (row 23).  Rocq's environment keeps
       no implementation to read, so [G]'s fields are constants with no
       body, as with [Declare Module];
     - a region renames every reference by [N.t]'s own path in its
       constants, to one target (row 25): [P], or a submodule of [P],
       includes [N], and [P]'s signature names [N.t] by its own path
       ([Parameter g : N.t -> nat]).  [P.g]'s implementation type gets the
       region's target, and its check declaration refuses;
     - a region still proposes each block's first target (row 26).  Before
       an in-place rewrite, the proposal must be the unique deepest target
       enclosing the declaration's owner.  Copies are owned by their region
       requesters: the first must pass that same veto and fixes provenance;
       a later requester with another deepest target, none or a tie is
       refused by [check_copy_reuse], even after the source name disappeared;
     - an implementation that reaches a declaration that SafeCheck refuses
       on its own is refused (row 24): the implementation of Stdlib's sealed
       [Rdefinitions.RbaseSymbolsImpl] reaches
       [Corelib.Classes.CMorphisms.subrelation_proper], which SafeCheck
       refuses alone, also without the implementation view, so [Rplus_comm]
       is refused; dispatch://BET-2451 is the fix. *)
  let apply_renamings wk =
    if ModPath.Map.is_empty wk.wk_regions then wk.wk_program
    else begin
      let quoting_env = ref wk.wk_program.env in
      (* The innermost region around [mp], with the renamings of every region
         around it, the innermost winning, except an outer renaming of a block
         that lies in that innermost region. *)
      let enclosing = ref ModPath.Map.empty in
      let rec region_of mp =
        match ModPath.Map.find_opt mp !enclosing with
        | Some region -> region
        | None ->
          let outer =
            match mp with
            | MPdot (parent, _) -> region_of parent
            | MPfile _ | MPbound _ -> None
          in
          let region =
            match ModPath.Map.find_opt mp wk.wk_regions, outer with
            | None, outer -> outer
            | Some renames, None -> Some (mp, renames)
            | Some renames, Some (_, outer_renames) ->
              let outer_renames =
                KerName.Map.filter
                  (fun source _ -> not (ModPath.subpath mp (KerName.modpath source)))
                  outer_renames
              in
              Some (mp, KerName.Map.union (fun _ inner _ -> Some inner) renames outer_renames)
          in
          enclosing := ModPath.Map.add mp region !enclosing;
          region
      in
      (* Each constant's final form, copies included. *)
      let finals = ref KerName.Map.empty in
      let computing = ref KerName.Set.empty in
      let rewriters = ref ModPath.Map.empty in
      let made = ref KerName.Map.empty in
      let origins = ref KerName.Map.empty in
      let track_origins = ModPath.Map.exists (fun _ renames -> has_two_targets renames) wk.wk_regions in
      let rec final kn =
        match KerName.Map.find_opt kn !finals with
        | Some pc -> pc
        | None ->
          let pc = KerName.Map.find kn wk.wk_program.constants in
          match region_of (KerName.modpath kn) with
          | None -> finals := KerName.Map.add kn pc !finals; pc
          | Some _ when KerName.Set.mem kn !computing -> pc
          | Some region ->
            computing := KerName.Set.add kn !computing;
            check_in_place kn (snd region) (constant_terms pc);
            let before = pc in
            (* The signature keeps its own terms: it states [M.t]. *)
            let rewrite = rewriter region in
            let decl = map_constant_terms rewrite pc.pc_decl in
            let body = Option.Smart.map rewrite pc.pc_body in
            let pc =
              if decl == pc.pc_decl && body == pc.pc_body then pc
              else begin
                quoting_env := add_kernel_constant kn decl !quoting_env;
                { pc with pc_decl = decl; pc_body = body }
              end
            in
            computing := KerName.Set.remove kn !computing;
            finals := KerName.Map.add kn pc !finals;
            remember_origins kn (snd region) before pc KerName.Map.empty;
            pc
      and rewriter ((region, renames) as key) =
        match ModPath.Map.find_opt region !rewriters with
        | Some rewrite -> rewrite
        | None ->
          let rewrite_ref = ref (fun t -> t) in
          let needs = ref KerName.Map.empty and deciding = ref KerName.Set.empty in
          let copies = ref KerName.Map.empty in
          (* Whether the region copies [kn]: its rewrite changes [kn]'s final
             form ([rewrite_names] keeps a term it does not change physically
             the same).  Constants form a DAG; a constant met again while its
             own answer is computed is taken as needing none. *)
          let needs_copy kn =
            match KerName.Map.find_opt kn !needs with
            | Some answer -> answer
            | None when KerName.Set.mem kn !deciding -> false
            | None ->
              deciding := KerName.Set.add kn !deciding;
              let pc = final kn and rewrite = !rewrite_ref in
              let answer =
                rewrite pc.pc_decl.const_type != pc.pc_decl.const_type
                || Option.cata (fun b -> rewrite b != b) false pc.pc_body
              in
              deciding := KerName.Set.remove kn !deciding;
              needs := KerName.Map.add kn answer !needs;
              answer
          in
          (* A constant of this region keeps its name: it is rewritten in
             place ([final]); one of a region inside it counts as outside. *)
          let in_region kn =
            match region_of (KerName.modpath kn) with
            | Some (inner, _) -> ModPath.equal inner region
            | None -> false
          in
          let const c =
            let kn = Constant.canonical c in
            if in_region kn
            || not (KerName.Map.mem kn wk.wk_program.constants || KerName.Map.mem kn !finals)
            || not (needs_copy kn)
            then c
            else
              match KerName.Map.find_opt kn !copies with
              | Some copy -> Constant.make1 copy
              | None ->
                let copy = Implementation.reserved_name kn (ModPath.to_string region) in
                copies := KerName.Map.add kn copy !copies;
                make_copy key kn copy;
                Constant.make1 copy
          in
          let mind m =
            match KerName.Map.find_opt (MutInd.canonical m) renames with
            | Some (target :: _) -> target
            | _ -> m
          in
          let rewrite = memoize_constr (Implementation.rewrite_names ~mind ~const) in
          rewrite_ref := rewrite;
          rewriters := ModPath.Map.add region rewrite !rewriters;
          rewrite
      and remember_origins kn renames before after inherited =
        if track_origins then begin
          let terms = constant_terms after in
          iter_names terms ~mind:(fun _ -> ())
            ~const:(fun c ->
                if KerName.Map.mem c wk.wk_program.constants then ignore (final c));
          origins := KerName.Map.add kn
              (blocks_involved !origins renames (constant_terms before) terms inherited) !origins
        end
      and make_copy ((region, renames) as key) kn copy =
        let pc = final kn and rewrite = rewriter key in
        let decl = map_constant_terms rewrite pc.pc_decl in
        let copied =
          { pc_decl = decl; pc_body = Option.map rewrite pc.pc_body;
            pc_signature = Option.map (map_constant_terms rewrite) pc.pc_signature }
        in
        quoting_env := add_kernel_constant copy decl !quoting_env;
        finals := KerName.Map.add copy copied !finals;
        let inherited = Option.default KerName.Map.empty (KerName.Map.find_opt kn !origins) in
        remember_origins copy renames pc copied inherited;
        let provenance = Option.default KerName.Map.empty (KerName.Map.find_opt copy !origins) in
        made := KerName.Map.add copy
            { copy_region = region; copy_original = kn; copy_provenance = provenance } !made;
        report (fun () ->
            Pp.(str "region " ++ ModPath.print region ++ str " copies " ++ KerName.print kn
                ++ str " as " ++ KerName.print copy))
      in
      List.iter (fun kn -> ignore (final kn)) wk.wk_constant_order;
      let hidden =
        KerName.Map.mapi
          (fun kn mib ->
             match region_of (KerName.modpath kn) with
             | None -> mib
             | Some region ->
               check_in_place kn (snd region) (mind_terms mib);
               let mib' = map_mind_terms (rewriter region) mib in
               if mib' != mib then
                 quoting_env := Environ.add_mind (MutInd.make1 kn) mib' !quoting_env;
               mib')
          wk.wk_hidden_blocks
      in
      if track_origins then begin
        (* The requesters: constants in walk order, then hidden blocks in
           reverse [KerName.Map.fold] order.  That order is fixed, by hash and
           not by name.  The order of the blocks changes only which refusal
           message and trace lines appear. *)
        let constant_requesters =
          List.map (fun kn -> kn, constant_terms (final kn)) wk.wk_constant_order
        in
        let block_requesters =
          KerName.Map.fold (fun kn mib acc -> (kn, mind_terms mib) :: acc) hidden []
        in
        check_copy_reuse ~region_of !made (constant_requesters @ block_requesters)
      end;
      { wk.wk_program with env = !quoting_env; constants = !finals }
    end

  let prepare ~bypass ~opaque_access env trm =
    apply_renamings (walk ~bypass ~opaque_access env trm)
end

(** {6 Row 21: the shape of a match} *)

(* Row 21: [CaseCompat] gives each branch of a match the declarations of its
   constructor in the block that the environment holds, which must be as many
   as the branch binds, and the return clause the block's indices and the
   matched term.  A block other than the one the match was typed against has
   other counts: a signature's inductive whose constructor has another number
   of let-ins than the implementation's, which Rocq 9.2+rc2 accepts (the class
   of rocq-prover/rocq#22387).  The quoter stops here with an error that names
   the inductive, where [CaseCompat] would fail an assertion.  A match the
   kernel typed against the block it names (every quotation outside
   SafeCheck's implementation view) passes, so the text names no caller;
   SafeCheck's view adds the declaration it was quoting
   ([Implementation.declaration_failure]).  A match that passes allocates
   nothing; the error is built only where a count differs. *)
let case_shape_name mind id = KerName.print (KerName.make (MutInd.modpath mind) id)

let refuse_case_shape mind mip what =
  CErrors.user_err
    Pp.(str "The quoter finds a match on " ++ case_shape_name mind mip.mind_typename ++ what)

let case_shape_binds what n owner m =
  Pp.(str " whose " ++ what ++ str " binds " ++ int n ++ str " declarations where "
      ++ str owner ++ str " has " ++ int m ++ str ".")

let check_case_shape (mind, i) mib predctx brs =
  let mip = mib.mind_packets.(i) in
  let indices = mip.mind_nrealdecls + 1 in
  if not (Int.equal (Array.length predctx) indices) then
    refuse_case_shape mind mip
      (case_shape_binds (Pp.str "return clause") (Array.length predctx) "the inductive" indices);
  if not (Int.equal (Array.length brs) (Array.length mip.mind_consnames)) then
    refuse_case_shape mind mip
      Pp.(str " with " ++ int (Array.length brs) ++ str " branches where the inductive has "
          ++ int (Array.length mip.mind_consnames) ++ str " constructors.");
  for j = 0 to Array.length brs - 1 do
    let nas, _ = brs.(j) in
    let n = Array.length nas and m = mip.mind_consnrealdecls.(j) in
    if not (Int.equal n m) then
      refuse_case_shape mind mip
        (case_shape_binds Pp.(str "branch for " ++ case_shape_name mind mip.mind_consnames.(j))
           n "the constructor" m)
  done

module type BaseQuoter =
sig
  include Reification

  val mkRel : quoted_int -> t
  val mkVar : quoted_ident -> t
  val mkEvar : quoted_int -> t array -> t
  val mkSort : quoted_sort -> t
  val mkCast : t -> quoted_cast_kind -> t -> t
  val mkProd : quoted_aname -> t -> t -> t
  val mkLambda : quoted_aname -> t -> t -> t
  val mkLetIn : quoted_aname -> t -> t -> t -> t
  val mkApp : t -> t array -> t
  val mkConst : quoted_kernel_name -> quoted_univ_instance -> t
  val mkInd : quoted_inductive -> quoted_univ_instance -> t
  val mkConstruct : quoted_inductive * quoted_int -> quoted_univ_instance -> t
  val mkCase : (quoted_inductive * quoted_int * quoted_relevance * bool) ->
    (quoted_univ_instance * t array * quoted_aname array * t) -> (* predicate: instance, params, binder names, return type *)
     t -> (quoted_aname array * t) list (* branches *) -> t
  val mkProj : quoted_proj -> t -> t
  val mkFix : (quoted_int array * quoted_int) * (quoted_aname array * t array * t array) -> t
  val mkCoFix : (quoted_int array * quoted_int) * (quoted_aname array * t array * t array) -> t
  val mkInt : quoted_int63 -> t
  val mkFloat : quoted_float64 -> t
  val mkString : quoted_pstring -> t
  val mkArray : quoted_univ_level -> t array -> default:t -> ty:t -> t

  val mkBindAnn : quoted_name -> quoted_relevance -> quoted_aname
  val mkName : quoted_ident -> quoted_name
  val mkAnon : unit -> quoted_name

  val quote_ident : Id.t -> quoted_ident
  val quote_name : Name.t -> quoted_name
  val quote_aname : Name.t Constr.binder_annot -> quoted_aname
  val quote_relevance : Sorts.relevance -> quoted_relevance
  val quote_int : int -> quoted_int
  val quote_bool : bool -> quoted_bool
  val quote_sort : Sorts.t -> quoted_sort
  val quote_sort_quality_or_set : UnivGen.QualityOrSet.t -> quoted_sort_quality_or_set
  val quote_cast_kind : Constr.cast_kind -> quoted_cast_kind
  val quote_kn : KerName.t -> quoted_kernel_name
  val quote_inductive : quoted_kernel_name * quoted_int -> quoted_inductive
  val quote_proj : quoted_inductive -> quoted_int -> quoted_int -> quoted_proj

  (* Primitive objects *)
  val quote_int63 : Uint63.t -> quoted_int63
  val quote_float64 : Float64.t -> quoted_float64
  val quote_pstring : Pstring.t -> quoted_pstring

  val quote_constraint_type : Univ.UnivConstraint.kind -> quoted_constraint_type
  val quote_univ_constraint : Univ.UnivConstraint.t -> quoted_univ_constraint
  val quote_univ_level : Univ.Level.t -> quoted_univ_level
  val quote_univ_instance : UVars.Instance.t -> quoted_univ_instance
  val quote_univ_constraints : Univ.UnivConstraints.t -> quoted_univ_constraints
  val quote_univ_context : UVars.UContext.t -> quoted_univ_context
  val quote_contextset : Univ.ContextSet.t -> quoted_contextset
  val quote_variance : UVars.Variance.t -> quoted_variance
  val quote_abstract_univ_context : UVars.AbstractContext.t -> quoted_abstract_univ_context

  val mkMonomorphic_entry : unit -> quoted_universes_entry
  val mkPolymorphic_entry : quoted_univ_context -> quoted_universes_entry

  val mkMonomorphic_ctx : unit -> quoted_universes_decl
  val mkPolymorphic_ctx : quoted_abstract_univ_context -> quoted_universes_decl

  val quote_mind_finiteness : Declarations.recursivity_kind -> quoted_mind_finiteness
  val quote_mutual_inductive_entry :
    quoted_mind_finiteness * quoted_context (* params *) * quoted_ind_entry list *
    quoted_universes_entry * quoted_variance option list option ->
    quoted_mind_entry

  val quote_definition_entry : t option -> t -> quoted_universes_entry -> quoted_definition_entry
  val quote_parameter_entry : t -> quoted_universes_entry -> quoted_parameter_entry
  val quote_constant_entry : (quoted_definition_entry, quoted_parameter_entry) sum -> quoted_constant_entry

  (* val quote_entry : (quoted_constant_entry, quoted_mind_entry) sum option > quoted_entry *)

  val quote_context_decl : quoted_aname -> t option -> t -> quoted_context_decl
  val quote_context : quoted_context_decl list -> quoted_context

  val mk_one_inductive_body :
    quoted_ident *
    quoted_context (* ind indices context *) *
    quoted_sort (* ind sort *) *
    t (* ind type *) *
    quoted_sort_quality_or_set *
    (quoted_ident * quoted_context (* arguments context *) *
      t list (* indices in the conclusion *) *
      t (* constr type *) *
      quoted_int (* arity (w/o lets) *)) list *
    (quoted_ident * quoted_relevance *  t (* projection type *)) list *
    quoted_relevance ->
    quoted_one_inductive_body

  val mk_mutual_inductive_body :
    quoted_mind_finiteness
    -> quoted_int (* number of params (no lets) *)
    -> quoted_context (* parameters context with lets *)
    -> quoted_one_inductive_body list
    -> quoted_universes_decl
    -> quoted_variance list option
    -> quoted_mutual_inductive_body

  val mk_constant_body : t (* type *) -> t option (* body *) -> quoted_universes_decl -> quoted_relevance -> quoted_constant_body

  val mk_inductive_decl : quoted_mutual_inductive_body -> quoted_global_decl

  val mk_constant_decl : quoted_constant_body -> quoted_global_decl

  val empty_global_declarations : unit -> quoted_global_declarations
  val add_global_decl : quoted_kernel_name -> quoted_global_decl -> quoted_global_declarations -> quoted_global_declarations

  type pre_quoted_retroknowledge =
    { retro_int63 : quoted_kernel_name option;
      retro_float64 : quoted_kernel_name option;
      retro_string : quoted_kernel_name option;
      retro_array : quoted_kernel_name option;
      retro_ops : (quoted_kernel_name * prim_op) list;
      retro_bool : quoted_inductive option }

  val quote_retroknowledge : pre_quoted_retroknowledge -> quoted_retroknowledge

  val mk_global_env : quoted_contextset -> quoted_global_declarations -> quoted_retroknowledge -> quoted_global_env
  val mk_program : quoted_global_env -> t -> quoted_program
end



module Quoter (Q : BaseQuoter) =
struct

  let push_rel decl (in_prop, env) = (in_prop, Environ.push_rel decl env)
  let push_rel_context ctx (in_prop, env) = (in_prop, Environ.push_rel_context ctx env)

  let get_abstract_inductive_universes iu =
    match iu with
    | Declarations.Monomorphic -> UVars.UContext.empty
    | Polymorphic ctx -> UVars.AbstractContext.repr ctx

  let template_inverse_substitution template =
    let bound_instance =
      UVars.UContext.instance
        (UVars.AbstractContext.repr template.template_context)
    in
    let _, bound_levels =
      UVars.Instance.to_array bound_instance
    in
    let _, default_levels =
      UVars.Instance.to_array template.template_defaults
    in
    let level_substitution =
      assert (Array.length default_levels = Array.length bound_levels);
      let rec add_levels index substitution =
        if index = Array.length default_levels then substitution
        else
          add_levels (index + 1)
            (Univ.Level.Map.add default_levels.(index) bound_levels.(index)
               substitution)
      in
      add_levels 0 Univ.Level.Map.empty
    in
    ((Sorts.QVar.Map.empty, level_substitution),
     UVars.Instance.of_array ([||], bound_levels))

  let named_template_context template =
    let { UVars.quals = _; UVars.univs } =
      UVars.AbstractContext.names template.template_context
    in
    let univs =
      Array.mapi
        (fun index _ ->
           Names.Name (Names.Id.of_string ("template" ^ string_of_int index)))
        univs
    in
    UVars.AbstractContext.make { UVars.quals = [||]; UVars.univs }
      (UVars.UContext.constraints
         (UVars.AbstractContext.repr template.template_context))

  type template_universe_context = {
    mutable universe_levels : Univ.Level.t Univ.Universe.Map.t;
    mutable fresh_definitions : Univ.Universe.t Univ.Level.Map.t;
    mutable fresh_levels : Univ.Level.Set.t;
    mutable fresh_constraints : Univ.UnivConstraints.t;
    mutable next_fresh_level : int;
    (* One global level strictly above every level of the quoted program
       ([quote_term_rec] adds [l < top] for each), used by
       [template_instance ~canonical]. *)
    mutable top_level : Univ.Level.t option;
  }

  let make_template_universe_context () = {
    universe_levels = Univ.Universe.Map.empty;
    fresh_definitions = Univ.Level.Map.empty;
    fresh_levels = Univ.Level.Set.empty;
    fresh_constraints = Univ.UnivConstraints.empty;
    next_fresh_level = 0;
    top_level = None;
  }

  let fresh_template_level graph context =
    let dirpath =
      Names.DirPath.make [Names.Id.of_string "MetaRocq";
                          Names.Id.of_string "Template"]
    in
    let rec fresh () =
      let index = context.next_fresh_level in
      context.next_fresh_level <- index + 1;
      let level =
        Univ.Level.make (Univ.UGlobal.make dirpath "algebraic" index)
      in
      match UGraph.check_declared_universes graph
              (Univ.Level.Set.singleton level) with
      | Ok () -> fresh ()
      | Error _ -> level
    in
    fresh ()

  (* Declaration-scoped state keeps diagnostics, local universe representatives,
     cache dependencies and in-progress declarations together so one
     exception-safe swap restores the whole declaration boundary. *)

  (* Per-declaration scope for algebraic template universes whose components
     mention bound universe variables of the enclosing polymorphic
     declaration.  Such a universe cannot be replaced by a fresh *global*
     level (the global context forbids variable levels); instead we add a
     fresh *bound* level [Var (ls_n_orig + k)] to the declaration's own
     abstract universe context, lower-bounded by the components.  Every use
     site of the declaration then supplies, for that extra level, the
     component expression instantiated at the use's own universe instance
     (see [extend_instance_for_decl]). *)
  type local_scope = {
    ls_n_orig : int;
    mutable ls_memo : Univ.Level.t Univ.Universe.Map.t;
    mutable ls_definitions : Univ.Universe.t array;
    mutable ls_exprs : Univ.Universe.t list;        (* fresh-var exprs, reversed *)
    mutable ls_constraints : Univ.UnivConstraints.t;
    mutable ls_next : int;
  }

  (* The active scope is held by [current_declaration_state]. *)

  (* What the quoted value of one kernel subterm was computed from, besides the
     subterm itself and the global declarations.  [quote_term_remember] uses it
     to decide whether its cache may return that value at another occurrence of
     the same physical subterm; the argument is in the comment there.
     - [qd_depth] is [Environ.nb_rel] of the environment the subterm was quoted
       in.
     - [qd_max_rel] is the largest free de Bruijn index of the subterm, 0 if it
       is closed.  It is a property of the term alone.
     - The flags say that the subterm, or one of its subterms, read that part
       of the context.  [qd_env] and [qd_scope] keep what was read: the
       environment while [qd_retypes] or [qd_graph] holds, the local scope while
       [qd_reads_scope] holds.  Retyping also records [qd_typing_flags], so a
       cached record is not reused under different typing flags.  A cached
       record without those flags keeps neither, so the cache does not retain
       environments. *)
  type quote_dependencies = {
    qd_depth : int;
    mutable qd_env : Environ.env;
    mutable qd_scope : local_scope option;
    mutable qd_max_rel : int;
    (* [template_instance] retyped an argument in [qd_env]. *)
    mutable qd_retypes : bool;
    (* The exact flags [Retyping] used for this entry. *)
    qd_typing_flags : Declarations.typing_flags;
    (* [read_local_scope] read the declaration-local universe scope. *)
    mutable qd_reads_scope : bool;
    (* [read_universe_graph] read the universe graph of [qd_env]. *)
    mutable qd_graph : bool;
    (* The subterm refers to a declaration that was still being quoted, whose
       extra universe levels ([extended_constants], [extended_inductives]) were
       not known yet.  Quoting it again later can give another value, so it is
       never cached. *)
    mutable qd_unstable : bool;
  }

  let new_quote_dependencies env =
    { qd_depth = Environ.nb_rel env; qd_env = env;
      qd_scope = None; qd_max_rel = 0; qd_retypes = false;
      qd_typing_flags = Environ.typing_flags env; qd_reads_scope = false;
      qd_graph = false; qd_unstable = false }

  type declaration_state = {
    ds_name : string;
    ds_scope : local_scope option;
    ds_dependencies : quote_dependencies;
    ds_in_progress : Names.KNset.t;
  }

  let current_declaration_state =
    ref {
      ds_name = "<toplevel>";
      ds_scope = None;
      ds_dependencies = new_quote_dependencies Environ.empty_env;
      ds_in_progress = Names.KNset.empty;
    }

  let with_declaration_state state f =
    let saved = !current_declaration_state in
    current_declaration_state := state;
    match f () with
    | result ->
      current_declaration_state := saved;
      result
    | exception e ->
      let e = Exninfo.capture e in
      current_declaration_state := saved;
      Exninfo.iraise e


  let current_dependencies () =
    (!current_declaration_state).ds_dependencies

  let read_local_scope () =
    let state = !current_declaration_state in
    let dependencies = state.ds_dependencies in
    dependencies.qd_reads_scope <- true;
    dependencies.qd_scope <- state.ds_scope;
    state.ds_scope

  let same_local_scope left right =
    match left, right with
    | None, None -> true
    | Some left, Some right -> left == right
    | _ -> false

  let read_universe_graph env =
    (current_dependencies ()).qd_graph <- true;
    Environ.universes env

  let retype_template_argument env sigma arg =
    (current_dependencies ()).qd_retypes <- true;
    EConstr.to_constr sigma
      (Retyping.get_type_of env sigma (EConstr.of_constr arg))

  (* A template [Ind] or [Construct] [head] applied to fewer arguments than a
     full application, eta-expanded: [fun Δ => head args (Rel k) .. (Rel 1)],
     where [Δ] are the first [k] products of the kernel's type of
     [head args] after whd_all (template levels bound by a missing argument
     take their defaults, kernel/inductive.ml).  [Δ] can also hold levels of
     the given arguments, for example of a sort argument substituted into a
     dependent binder type.  The kernel stores no universe instance on a
     template occurrence, so it compares two occurrences of a template
     inductive by their arguments alone (kernel/conversion.ml compares empty
     instances trivially and eta-expands only cumulative polymorphic
     inductives).  PCUIC gives each occurrence an instance, compares the
     instance of a partial application exactly and has no eta, so the
     translation gives PCUIC the expanded, fully applied form, whose instance
     is compared by its variance.

     The translation trusts this step: for every under-applied template
     [h a1 .. am], Rocq's kernel accepts the original wherever it accepts
     [fun (x : Δ) => h a1 .. am x ..].  The kernel reads the lambda shape of a
     term only for a fixpoint body, which [quote_fixpoint] checks on the
     original term.  [None] when [head] is not a template inductive or
     constructor, or is fully applied. *)
  let eta_expand_template_partial env sigma head args =
    let full_arity mind ctor =
      let mib = Environ.lookup_mind (fst mind) env in
      match mib.Declarations.mind_template with
      | None -> None
      | Some _ ->
        let mip = mib.Declarations.mind_packets.(snd mind) in
        Some
          (mib.Declarations.mind_nparams
           + (match ctor with
              | None -> mip.Declarations.mind_nrealargs
              | Some c -> mip.Declarations.mind_consnrealargs.(c - 1)))
    in
    let arity =
      match Constr.kind head with
      | Constr.Ind (mind, _) -> full_arity mind None
      | Constr.Construct ((mind, c), _) -> full_arity mind (Some c)
      | _ -> None
    in
    match arity with
    | Some n when Array.length args < n ->
      let k = n - Array.length args in
      let partial = Constr.mkApp (head, args) in
      let rec split k ctx ty =
        if Int.equal k 0 then ctx
        else
          match Constr.kind (Reduction.whd_all (Environ.push_rel_context ctx env) ty) with
          | Constr.Prod (na, dom, codom) ->
            split (k - 1)
              (Context.Rel.add (Context.Rel.Declaration.LocalAssum (na, dom)) ctx)
              codom
          | _ ->
            CErrors.anomaly
              Pp.(str "The type of a partial application of a template inductive has too few products.")
      in
      let binders = split k Context.Rel.empty (retype_template_argument env sigma partial) in
      let body =
        Constr.mkApp (Vars.lift k partial, Array.init k (fun i -> Constr.mkRel (k - i)))
      in
      Some (Term.it_mkLambda_or_LetIn body binders)
    | _ -> None

  let note_declaration_reference kn =
    let state = !current_declaration_state in
    if Names.KNset.mem kn state.ds_in_progress then
      state.ds_dependencies.qd_unstable <- true

  (* The cache is used only under an evar map with no evars, no conversion
     problems, no local universes and no flexible universe variables, as made
     by [Evd.from_env].  Under such a map [EConstr.to_constr] and [Retyping]
     find no evar to expand, and the universe substitution they apply is the
     identity, so every usable evar map gives the same quotation. *)
  let quote_cache_usable sigma =
    Evd.is_empty sigma && UState.is_empty (Evd.ustate sigma)

  (* Two rel contexts give every retyping the same result when they have the
     same declarations up to binder names: [Retyping] and [Reduction] read a
     declaration's type and body, never its name.  The walk stops at the first
     physically shared tail. *)
  let rec rel_contexts_agree ctx1 ctx2 =
    ctx1 == ctx2 ||
    match ctx1, ctx2 with
    | Context.Rel.Declaration.LocalAssum (_, t1) :: ctx1,
      Context.Rel.Declaration.LocalAssum (_, t2) :: ctx2 ->
      Constr.equal t1 t2 && rel_contexts_agree ctx1 ctx2
    | Context.Rel.Declaration.LocalDef (_, b1, t1) :: ctx1,
      Context.Rel.Declaration.LocalDef (_, b2, t2) :: ctx2 ->
      Constr.equal b1 b2 && Constr.equal t1 t2 && rel_contexts_agree ctx1 ctx2
    | _ -> false

  (* Whether a value cached with dependencies [deps] is the value quoting the
     same subterm would compute now, in [env]. *)
  let quote_dependencies_hold deps env =
    (not deps.qd_retypes
     || (Environ.same_flags deps.qd_typing_flags (Environ.typing_flags env)
         && Environ.named_context_val env
            == Environ.named_context_val deps.qd_env
         && (deps.qd_max_rel <= 0
             || rel_contexts_agree (Environ.rel_context env)
                  (Environ.rel_context deps.qd_env))))
    && (not deps.qd_reads_scope
        || same_local_scope (read_local_scope ()) deps.qd_scope)
    && (not deps.qd_graph
        || read_universe_graph env == Environ.universes deps.qd_env)

  (* Charge the reads of a subterm, quoted at rel depth [depth], to [parent]. *)
  let add_quote_dependencies parent child depth =
    let max_rel = child.qd_max_rel - (depth - parent.qd_depth) in
    if max_rel > parent.qd_max_rel then parent.qd_max_rel <- max_rel;
    if child.qd_retypes then parent.qd_retypes <- true;
    if child.qd_reads_scope then begin
      parent.qd_reads_scope <- true;
      parent.qd_scope <- child.qd_scope
    end;
    if child.qd_graph then parent.qd_graph <- true;
    if child.qd_unstable then parent.qd_unstable <- true

  (* Drop what a finished record does not need before the cache keeps it. *)
  let release_quote_dependencies deps =
    if not (deps.qd_retypes || deps.qd_graph) then
      deps.qd_env <- Environ.empty_env;
    if not deps.qd_reads_scope then deps.qd_scope <- None

  (* Declarations whose abstract universe context we extended with extra bound
     levels, together with the component expressions (over the declaration's
     original bound variables) that those levels stand for, in index order. *)
  let extended_constants : Univ.Universe.t list Names.KerName.Map.t ref =
    ref Names.KerName.Map.empty

  let extended_inductives : Univ.Universe.t list Names.KerName.Map.t ref =
    ref Names.KerName.Map.empty

  let universe_has_var_component universe =
    List.exists
      (fun (level, _) -> not (Option.is_empty (Univ.Level.var_index level)))
      (Univ.Universe.repr universe)

  let normalize_local_universe scope universe =
    let rec expand_component shift level =
      match Univ.Level.var_index level with
      | Some index
        when index >= scope.ls_n_orig
          && index < scope.ls_n_orig + Array.length scope.ls_definitions ->
        List.concat_map
          (fun (component, component_shift) ->
             expand_component (shift + component_shift) component)
          (Univ.Universe.repr
             scope.ls_definitions.(index - scope.ls_n_orig))
      | _ -> [level, shift]
    in
    Univ.Universe.unrepr
      (List.concat_map
         (fun (level, shift) -> expand_component shift level)
         (Univ.Universe.repr universe))

  (* The components of [universe] that are not bound universe variables, as one
     universe, when there are at least two of them. *)
  let global_part universe =
    match
      List.filter
        (fun (level, _) -> Option.is_empty (Univ.Level.var_index level))
        (Univ.Universe.repr universe)
    with
    | _ :: _ :: _ as components -> Some (Univ.Universe.unrepr components)
    | _ -> None

  (* A fresh bound level for [universe], lower-bounded by its components and,
     when [universe] has two or more global components [G], by the global level
     [global_level max(G)] that represents [max(G)] everywhere in the program.
     A constructor argument whose sort is a maximum of some of those global
     levels is quoted as a fresh global level [h], and the inductive-sort check
     needs [h <= level]; [h] may be minted only after this declaration's context
     is finished.  The upper-bound pass adds [h <= global_level max(G)] when the
     source graph proves [D_h <= max(G)], and PCUIC chains the two.  The bound
     holds under the valuation that gives each representative the value of its
     definition, so the extension stays conservative.  [global_level] answers
     [None] where no global level can be minted; the bound is then omitted. *)
  let local_fresh_var ~global_level scope universe =
    let universe = normalize_local_universe scope universe in
    match
      try Some (Univ.Universe.Map.find universe scope.ls_memo)
      with Not_found -> None
    with
    | Some level -> level
    | None ->
      let level = Univ.Level.var (scope.ls_n_orig + scope.ls_next) in
      scope.ls_next <- scope.ls_next + 1;
      let constraints =
        List.fold_left
          (fun constraints (component, shift) ->
             let kind =
               match shift with
               | 0 -> Univ.UnivConstraint.Le
               | 1 -> Univ.UnivConstraint.Lt
               | _ ->
                 CErrors.user_err
                   Pp.(str "Quoting template universe offsets above one is not supported.")
             in
             Univ.UnivConstraints.add (component, kind, level) constraints)
          scope.ls_constraints (Univ.Universe.repr universe)
      in
      let constraints =
        match Option.bind (global_part universe) global_level with
        | None -> constraints
        | Some global ->
          Univ.UnivConstraints.add (global, Univ.UnivConstraint.Le, level)
            constraints
      in
      scope.ls_memo <- Univ.Universe.Map.add universe level scope.ls_memo;
      scope.ls_definitions <-
        Array.append scope.ls_definitions [| universe |];
      scope.ls_exprs <- universe :: scope.ls_exprs;
      scope.ls_constraints <- constraints;
      level
  let extend_abstract_context auctx scope =
    let repr = UVars.AbstractContext.repr auctx in
    let { UVars.quals; UVars.univs } =
      UVars.AbstractContext.names auctx
    in
    let extra =
      Array.init scope.ls_next
        (fun k ->
           Names.Name
             (Names.Id.of_string ("template_alg" ^ string_of_int k)))
    in
    let new_pcon =
      Univ.UnivConstraints.fold
        (fun cstr pcon -> PConstraints.add_univ cstr pcon)
        scope.ls_constraints
        (UVars.UContext.constraints repr)
    in
    UVars.AbstractContext.make
      { UVars.quals; UVars.univs = Array.append univs extra } new_pcon

  (* [auctx] with [Var k <= top] for each of its bound levels.  Every instance
     the quoted program gives a polymorphic declaration is made of levels at
     most [top]: [top] itself (canonical template instances), global levels
     below it (constrained in [quote_term_rec]), and bound levels of other
     polymorphic declarations (constrained here).  So the extra constraints
     reject no use site, and inside the declaration they let PCUIC derive
     [Type@{Var k} <= Type@{top}] where a canonical instance needs it. *)
  let constrain_below_top top auctx =
    let repr = UVars.AbstractContext.repr auctx in
    let _, levels = UVars.Instance.to_array (UVars.UContext.instance repr) in
    let pcon =
      Array.fold_left
        (fun pcon level ->
           PConstraints.add_univ (level, Univ.UnivConstraint.Le, top) pcon)
        (UVars.UContext.constraints repr) levels
    in
    UVars.AbstractContext.make (UVars.AbstractContext.names auctx) pcon

  (* Every universe level is at least [Set], so [max(Set, u1, ..., un)] equals
     [max(u1, ..., un)] when a non-[Set] component is present.  Removing that
     redundant component before minting representatives prevents list's
     intrinsic [max(Set, u)] result sort from introducing a spurious second
     universe parameter.

     Only the component [(Set, 0)] is redundant.  [Set+n] for [n > 0] is not:
     [max(Set+1, u)] and [u] differ whenever [u] may be [Set], and dropping
     the offset would turn the obligation of a cast from [Type@{max(Set+1,u)}]
     to [Type@{u}] into a reflexive one.  A positive offset is kept, and the
     algebraic universe then gets a representative with its lower bounds. *)
  let simplify_template_universe universe =
    let components = Univ.Universe.repr universe in
    let redundant_set (level, shift) =
      Univ.Level.equal level Univ.Level.set && Int.equal shift 0
    in
    if List.exists (fun component -> not (redundant_set component)) components
    then
      Univ.Universe.unrepr
        (List.filter (fun component -> not (redundant_set component))
           components)
    else universe
  let normalize_global_universe context universe =
    let rec expand_component shift level =
      match
        try Some (Univ.Level.Map.find level context.fresh_definitions)
        with Not_found -> None
      with
      | Some definition ->
        List.concat_map
          (fun (component, component_shift) ->
             expand_component (shift + component_shift) component)
          (Univ.Universe.repr definition)
      | None -> [level, shift]
    in
    Univ.Universe.unrepr
      (List.concat_map
         (fun (level, shift) -> expand_component shift level)
         (Univ.Universe.repr universe))

  let fresh_template_upper_bounds leq graph univs definitions constraints =
    let definition_of level =
      match Univ.Level.Map.find_opt level definitions with
      | Some definition -> definition
      | None -> Univ.Universe.make level
    in
    let candidates =
      Univ.Level.Map.fold
        (fun level _ candidates -> Univ.Level.Set.add level candidates)
        definitions
        (Univ.Level.Set.inter univs (UGraph.domain graph))
    in
    let provably_leq u v =
      let levels =
        Univ.Level.Set.union
          (Univ.Universe.levels ~init:Univ.Level.Set.empty u)
          (Univ.Universe.levels ~init:Univ.Level.Set.empty v)
      in
      match UGraph.check_declared_universes graph levels with
      | Ok () -> leq graph u v
      | Error _ -> false
    in
    time Pp.(str "Computing fresh template upper bounds")
      (Univ.Level.Map.fold
         (fun fresh definition constraints ->
            Univ.Level.Set.fold
              (fun level constraints ->
                 if Univ.Level.equal fresh level
                    || not (provably_leq definition (definition_of level))
                 then constraints
                 else
                   Univ.UnivConstraints.add
                     (fresh, Univ.UnivConstraint.Le, level) constraints)
              candidates constraints)
         definitions)
      constraints



  let rec template_universe_level ?context env universe =
    let universe = simplify_template_universe universe in
    let universe =
      match context with
      | Some context -> normalize_global_universe context universe
      | None -> universe
    in
    let universe = simplify_template_universe universe in
    let is_top level =
      match context with
      | Some { top_level = Some top; _ } -> Univ.Level.equal level top
      | _ -> false
    in
    (* Every level of the program other than [top] is at most [top], so a
       maximum with a [top] component and no [top+n] component is [top].  This
       keeps [top] out of the fresh levels. *)
    let components = Univ.Universe.repr universe in
    if List.exists (fun (level, shift) -> Int.equal shift 0 && is_top level)
         components
       && not (List.exists (fun (level, shift) -> shift > 0 && is_top level)
                 components)
    then Option.get (Option.get context).top_level
    else
    match Univ.Universe.level universe with
    | Some level -> level
    | None ->
      if universe_has_var_component universe then begin
        (* Polymorphic scope: components include bound universe variables. *)
        match read_local_scope () with
        | Some scope ->
          let global_level globals =
            match context with
            | Some _ -> Some (template_universe_level ?context env globals)
            | None -> None
          in
          local_fresh_var ~global_level scope universe
        | None ->
          CErrors.user_err
            Pp.(str "Quoting algebraic template universe "
                ++ Univ.Universe.pr Univ.Level.raw_pr universe
                ++ str " with bound-variable components, in declaration "
                ++ str (!current_declaration_state).ds_name
                ++ str ", outside any polymorphic declaration, is not supported.")
      end else begin
        let graph =
          UGraph.set_type_in_type false (read_universe_graph (snd env))
        in
        let components = Univ.Universe.repr universe in
        (* Prefer reusing an already-declared level when the universe graph
           proves the algebraic expression equal to one of its components. *)
        let graph_equal_level =
          match
            UGraph.check_declared_universes graph
              (Univ.Universe.levels
                 ~init:Univ.Level.Set.empty universe)
          with
          | Error _ -> None
          | Ok () ->
            let rec find = function
              | [] -> None
              | (level, shift) :: rest ->
                if Int.equal shift 0
                   && UGraph.check_eq graph universe (Univ.Universe.make level)
                then Some level
                else find rest
            in
            find components
        in
        match graph_equal_level with
        | Some level -> level
        | None ->
          match context with
          | None ->
            CErrors.user_err
              Pp.(str "Quoting algebraic template universe "
                  ++ Univ.Universe.pr Univ.Level.raw_pr universe
                  ++ str " is not supported.")
          | Some context ->
            (* Global scope: introduce one fresh global level [l] with the
               lower-bound constraints [component <= l] (or [< l] for a unit
               shift).  Setting [v(l)] to the largest [v(component_i) + shift_i]
               satisfies these, so adding [l] is a conservative extension of the
               universe graph. *)
            match
              try Some (Univ.Universe.Map.find universe context.universe_levels)
              with Not_found -> None
            with
            | Some level -> level
            | None ->
              let level = fresh_template_level graph context in
              let constraints =
                List.fold_left
                  (fun constraints (component, shift) ->
                     let kind =
                       match shift with
                       | 0 -> Univ.UnivConstraint.Le
                       | 1 -> Univ.UnivConstraint.Lt
                       | _ ->
                         CErrors.user_err
                           Pp.(str "Quoting template universe offsets above one is not supported.")
                     in
                     Univ.UnivConstraints.add (component, kind, level) constraints)
                  context.fresh_constraints components
              in
              context.universe_levels <-
                Univ.Universe.Map.add universe level context.universe_levels;
              context.fresh_definitions <-
                Univ.Level.Map.add level universe context.fresh_definitions;
              context.fresh_levels <-
                Univ.Universe.levels
                  ~init:(Univ.Level.Set.add level context.fresh_levels)
                  universe;
              context.fresh_constraints <- constraints;
              level
      end

  (* At a use site of a declaration whose abstract universe context we
     extended, append one level per recorded component expression. *)
  let extend_instance ?context env exprs pu =
    let instance = ref pu in
    List.iter
      (fun e ->
         let e' = UVars.subst_instance_universe !instance e in
         let level = template_universe_level ?context env e' in
         let quals, levels = UVars.Instance.to_array !instance in
         instance :=
           UVars.Instance.of_array (quals, Array.append levels [| level |]))
      exprs;
    !instance

  (* At a use site [c@{pu}] of a declaration [c] whose abstract context was
     extended, append the corresponding extra levels. *)
  let extend_instance_for_decl ?context env kn pu =
    note_declaration_reference kn;
    match context with
    | None -> pu
    | Some _ ->
      match Names.KerName.Map.find_opt kn !extended_constants with
      | None -> pu
      | Some exprs -> extend_instance ?context env exprs pu

  let extend_instance_for_inductive ?context env mind pu =
    let kn = Names.MutInd.canonical (fst mind) in
    note_declaration_reference kn;
    match context with
    | None -> pu
    | Some _ ->
      match Names.KerName.Map.find_opt kn !extended_inductives with
      | None -> pu
      | Some exprs -> extend_instance ?context env exprs pu

  (* PCUIC sorts can contain algebraic universes, but template-inductive
     instances cannot.  Use the same representative level for both: whenever
     a template instance at [u] is represented by [lambda_u], rewrite each
     explicit sort [Type@{u}] (and [QType@{u}]) in the translated declaration
     to [Type@{lambda_u}].  In particular, this keeps the translated type of a
     polymorphic body such as [iffT] aligned with its translated [prod]
     instance. *)
  let quote_sort_with_template ?universe_context env sort =
    match universe_context, sort with
    | None, _ -> Q.quote_sort sort
    | Some _, Sorts.Type universe ->
      let level =
        template_universe_level ?context:universe_context env universe
      in
      Q.quote_sort
        (Sorts.make Sorts.Quality.qtype (Univ.Universe.make level))
    | Some _, Sorts.QSort (quality, universe) ->
      let level =
        template_universe_level ?context:universe_context env universe
      in
      Q.quote_sort
        (Sorts.qsort quality (Univ.Universe.make level))
    | Some _, sort -> Q.quote_sort sort


  (* [~canonical:true] is for a [Case], where PCUIC compares the instance
     exactly ([global_variance_gen], PCUICEquality.v:46-76).  The kernel
     stores no instance there, and the instance inferred from the parameters'
     types is fixed at quotation: after PCUIC substitutes into the parameters,
     one kernel term can carry two instances (a [match .. in prod _ _] reached
     two ways).  So a level bound by a given parameter becomes the program's
     top level, which is above every parameter type and does not depend on
     it; the instance only types the predicate's binder and the parameters,
     which are below [top].  A partial application, the other place PCUIC
     compares an instance exactly, does not reach this function: the
     translation eta-expands it ([eta_expand_template_partial]). *)
  let template_instance ?universe_context ?(canonical = false) env sigma mind
      args default_instance =
    let mib = Environ.lookup_mind (fst mind) (snd env) in
    match universe_context, mib.Declarations.mind_template with
    | None, _ | _, None -> default_instance
    | Some _, Some template ->
      let bound_instance =
        UVars.UContext.instance
          (UVars.AbstractContext.repr template.template_context)
      in
      let _, bound_levels =
        UVars.Instance.to_array bound_instance
      in
      (* A template constraint bounds its level from above by a global level
         (kernel/inductive.ml, [instantiate_template_constraints]), which [top]
         would violate.  Such levels keep the inferred instance. *)
      let constrained_levels =
        Univ.UnivConstraints.fold
          (fun (u, _, v) levels ->
             Univ.Level.Set.add u (Univ.Level.Set.add v levels))
          (UVars.UContext.univ_constraints
             (UVars.AbstractContext.repr template.template_context))
          Univ.Level.Set.empty
      in
      let keeps_inference bound = Univ.Level.Set.mem bound constrained_levels in
      (* The canonical substitution maps each level bound by a given argument
         to [top] and each level bound by a missing argument to its default,
         as the kernel does.  It reads no argument. *)
      let canonical_level =
        match canonical, universe_context with
        | true, Some { top_level = Some top; _ } ->
          let _, _, (_, substitution) =
            Inductive.instantiate_template_universes mib
              (List.map
                 (fun _ ~default:_ ->
                    Inductive.TemplateUniv (Univ.Universe.make top))
                 (Array.to_list args))
          in
          (fun bound ->
             match Univ.Level.var_index bound with
             | _ when keeps_inference bound -> None
             | None -> assert false
             | Some index ->
               Some
                 (template_universe_level ?context:universe_context env
                    (Int.Map.get index substitution)))
        | _ -> (fun _ -> None)
      in
      let needs_inference =
        Array.exists (fun bound -> Option.is_empty (canonical_level bound))
          bound_levels
      in
      (* Mirror the kernel's [make_param_univs] (kernel/typeops.ml:417-431):
         the template universe bound by a parameter is the conclusion sort of
         the argument's type viewed as an arity, so a parameter such as
         [P : A -> Type@{u}] (e.g. [sigT]) binds [u]. *)
      let argument_universe arg ~default:_ =
        let type_of_argument =
          retype_template_argument (snd env) sigma arg
        in
        match snd (Reduction.dest_arity (snd env) type_of_argument) with
        | Sorts.Prop -> Inductive.TemplateProp
        | Sorts.Set -> Inductive.TemplateUniv Univ.Universe.type0
        | Sorts.Type universe -> Inductive.TemplateUniv universe
        | Sorts.QSort (quality, universe) ->
          Inductive.TemplateAboveProp (quality, universe)
        | Sorts.SProp | exception Reduction.NotArity ->
          CErrors.user_err
            Pp.(str "Could not infer a template-inductive universe from its parameter.")
      in
      (* Retype the arguments only when some level is inferred from them. *)
      let universe_substitution =
        if needs_inference then
          let _, _, (_, substitution) =
            Inductive.instantiate_template_universes mib
              (List.map argument_universe (Array.to_list args))
          in
          substitution
        else Int.Map.empty
      in
      let levels =
        Array.map
          (fun bound ->
             match canonical_level bound with
             | Some level -> level
             | None ->
               match Univ.Level.var_index bound with
               | None -> assert false
               | Some index ->
                 template_universe_level ?context:universe_context env
                   (Int.Map.get index universe_substitution))
          bound_levels
      in
      UVars.Instance.of_array ([||], levels)

  let quote_universes_entry = function
    | Monomorphic_entry -> Q.mkMonomorphic_entry ()
    | Polymorphic_entry ctx -> Q.mkPolymorphic_entry (Q.quote_univ_context ctx)

  let quote_universes_decl decl templ =
    match decl with
    | Monomorphic -> Q.mkMonomorphic_ctx ()
    | Polymorphic ctx -> Q.mkPolymorphic_ctx (Q.quote_abstract_univ_context ctx)

  let quote_ugraph ?kept ?(extra_constraints = Univ.UnivConstraints.empty)
      (g : UGraph.t) =
    debug Pp.(fun () -> str"Quoting ugraph");
    let levels, cstrs, eqs =
      match kept with
      | None ->
        let cstrs, eqs = UGraph.constraints_of_universes g in
        UGraph.domain g, cstrs, eqs
      | Some l ->
        debug Pp.(fun () -> str"Quoting graph restricted to: " ++ Univ.Level.Set.pr Univ.Level.raw_pr l);
        (* Feedback.msg_debug Pp.(str"Graph is: "  ++ UGraph.pr_universes Univ.Level.raw_pr (UGraph.repr g)); *)
        let dom = UGraph.domain g in
        let kept = Univ.Level.Set.inter dom l in
        let kept = Univ.Level.Set.remove Univ.Level.set kept in
        let cstrs = time Pp.(str"Computing graph restriction") (UGraph.constraints_for ~kept) g in
        l, cstrs, []
    in
    let levels, cstrs =
      List.fold_right (fun eqs acc ->
        match Univ.Level.Set.elements eqs with
        | [] -> acc
        | x :: [] -> acc
        | x :: rest ->
          List.fold_right (fun p (levels, cstrs) ->
            (Univ.Level.Set.add p levels, Univ.UnivConstraints.add (x, Univ.UnivConstraint.Eq, p) cstrs)) rest acc)
        eqs (levels, cstrs)
    in
    let cstrs = Univ.UnivConstraints.union cstrs extra_constraints in
    let levels = Univ.Level.Set.add Univ.Level.set levels in
    debug Pp.(fun () -> str"Universe context: " ++ Univ.ContextSet.pr Univ.Level.raw_pr (levels, cstrs));
    time (Pp.str"Quoting universe context")
      (fun uctx -> Q.quote_contextset uctx) (levels, cstrs)

  let quote_inductive' (ind, i) : Q.quoted_inductive =
    Q.quote_inductive (Q.quote_kn (Names.MutInd.canonical ind), Q.quote_int i)

  let quote_rel_decl quote_term acc env sigma = function
      | Context.Rel.Declaration.LocalAssum (na, t) ->
        let t', acc = quote_term acc env sigma t in
        (Q.quote_context_decl (Q.quote_aname na) None t', acc)
      | Context.Rel.Declaration.LocalDef (na, b, t) ->
        let b', acc = quote_term acc env sigma b in
        let t', acc = quote_term acc env sigma t in
        (Q.quote_context_decl (Q.quote_aname na) (Some b') t', acc)

  let quote_rel_context quote_term acc env sigma ctx =
      let decls, env, acc =
        List.fold_right (fun decl (ds, env, acc) ->
            let x, acc = quote_rel_decl quote_term acc env sigma decl in
            (x :: ds, push_rel decl env, acc))
          ctx ([],env,acc) in
      Q.quote_context decls, acc

  let quote_binder b =
    Q.quote_aname b

  let quote_name_annots nas =
    Array.map quote_binder nas

  let quote_terms quote_term acc env sigma ts =
    let acc, ts =
      CArray.fold_left_map (fun acc t -> let (x, acc) = quote_term acc env sigma t in acc, x) acc ts
    in ts, acc

  let cofixpoint_arities ts =
    let cofix_arity t =
      let ctx, _concl = Term.decompose_prod_decls t in
      Context.Rel.nhyps ctx
    in Array.map cofix_arity ts

  let quote_term_remember ?universe_context
      ?(remember_universe_levels = fun _ -> ())
      ?(on_cache_hit = fun _ -> ())
      ?(on_cache_candidate = fun _ _ -> ())
      ?(on_cache_store = fun _ _ -> ())
      (add_constant : KerName.t -> 'a -> 'a)
      (add_inductive : Names.inductive -> Declarations.mutual_inductive_body -> 'a -> 'a) =
    (* Kernel terms are hash-consed DAGs; quoting them as trees duplicates every
       shared subterm. [quote_term] caches the quoted value of each kernel
       subterm by physical equality, so a shared subterm is quoted once and its
       quoted value is shared. OCaml values are immutable, so sharing changes
       no value.

       Template inductives are translated only when [universe_context] is
       given, which [quote_term_rec ~translate_template:true] does for
       SafeCheck. Without it, quotation is the kernel's own syntax: unquoting,
       [tmQuote], [tmQuoteRec] and erasure keep the template instances the
       kernel stores, as they expect.

       A cached value is returned only where quoting would compute the same
       value. Besides the subterm and the global declarations, quoting reads
       the following (recorded in [quote_dependencies], checked by
       [quote_dependencies_hold]):
       - The rel and named contexts, when [template_instance] retypes an
         argument. The rel context matters only if the subterm has a free
         [Rel]: the binders inside a closed subterm come from the subterm
         itself. Such a value is reused only under the same named context and
         a rel context with the same declarations ([rel_contexts_agree]).
       - [read_local_scope], for an algebraic universe over bound variables.
         Reused only in the same scope, whose memo already holds the levels the
         first quotation minted.
       - [read_universe_graph], for an algebraic universe over global levels.
         Reused only under the same graph.
       - [extended_constants]/[extended_inductives], which gain an entry when a
         declaration finishes quoting. A value that read a declaration still in
         progress is not cached ([qd_unstable]); every other entry is final.
       - [sigma]: the cache is used only under an evar map that
         [quote_cache_usable] accepts, and all such maps give the same result.
       A term's dependencies include those of its subterms. A hit skips the
       [add_constant]/[add_inductive] and [remember_universe_levels] calls of
       the subterm, which its miss made on this same closure; all of them only
       add to sets. *)
    let cache = make_constr_cache () in
    let remember_instance instance =
      let _, levels = UVars.Instance.to_array instance in
      let universe_levels =
        Array.fold_left
          (fun levels level -> Univ.Level.Set.add level levels)
          Univ.Level.Set.empty levels
      in
      remember_universe_levels universe_levels
    in
    let remember_sort = function
      | Sorts.Type universe | Sorts.QSort (_, universe) ->
        remember_universe_levels
          (Univ.Universe.levels ~init:Univ.Level.Set.empty universe)
      | _ -> ()
    in
    let rec quote_term (acc : 'a) env sigma trm =
      let parent_state = !current_declaration_state in
      let parent = parent_state.ds_dependencies in
      let depth = Environ.nb_rel (snd env) in
      let usable = quote_cache_usable sigma in
      let hash = if usable then constr_cache_hash trm else 0 in
      let hit =
        if not usable then None
        else match constr_cache_find cache hash trm with
          | Some (quoted, deps) ->
            on_cache_candidate trm deps;
            if quote_dependencies_hold deps (snd env) then
              Some (quoted, deps)
            else None
          | None -> None
      in
      match hit with
      | Some (quoted, deps) ->
        on_cache_hit trm;
        add_quote_dependencies parent deps depth;
        quoted, acc
      | None ->
        let deps = new_quote_dependencies (snd env) in
        let quoted, acc =
          with_declaration_state
            { parent_state with ds_dependencies = deps }
            (fun () -> quote_term_uncached acc env sigma trm)
        in
        add_quote_dependencies parent deps depth;
        if usable && not deps.qd_unstable then begin
          release_quote_dependencies deps;
          constr_cache_add cache hash trm (quoted, deps);
          on_cache_store trm deps
        end;
        quoted, acc
    and quote_term_uncached (acc : 'a) env sigma trm =
      let aux acc env trm =
      match Constr.kind trm with
      | Constr.Rel i ->
        (current_dependencies ()).qd_max_rel <- i;
        (Q.mkRel (Q.quote_int (i - 1)), acc)
      | Constr.Var v -> (Q.mkVar (Q.quote_ident v), acc)
      | Constr.Evar (n,args) ->
        let args = Evd.expand_existential0 sigma (n, args) in
	      let (args',acc) = quote_terms quote_term acc env sigma (Array.of_list args) in
         (Q.mkEvar (Q.quote_int (Evar.repr n)) args', acc)
      | Constr.Sort s ->
        let () = remember_sort s in
        (Q.mkSort (quote_sort_with_template ?universe_context env s), acc)
      | Constr.Cast (c,k,t) ->
              let (c',acc) = quote_term acc env sigma c in
              let (t',acc) = quote_term acc env sigma t in
        let k' = Q.quote_cast_kind k in
        (Q.mkCast c' k' t', acc)

      | Constr.Prod (n,t,b) ->
              let (t',acc) = quote_term acc env sigma t in
        let env = push_rel (toDecl (n, None, t)) env in
        let (b',acc) = quote_term acc env sigma b in
        (Q.mkProd (Q.quote_aname n) t' b', acc)

      | Constr.Lambda (n,t,b) ->
	      let (t',acc) = quote_term acc env sigma t in
              let (b',acc) = quote_term acc (push_rel (toDecl (n, None, t)) env) sigma b in
        (Q.mkLambda (Q.quote_aname n) t' b', acc)

      | Constr.LetIn (n,e,t,b) ->
	      let (e',acc) = quote_term acc env sigma e in
	      let (t',acc) = quote_term acc env sigma t in
	      let (b',acc) = quote_term acc (push_rel (toDecl (n, Some e, t)) env) sigma b in
      	(Q.mkLetIn (Q.quote_aname n) e' t' b', acc)

      | Constr.App (f,xs) ->
        begin match Constr.kind f with
        | Constr.Ind (mind, pu) ->
          let () = remember_instance pu in
          let mib = Environ.lookup_mind (fst mind) (snd env) in
          let acc = add_inductive mind mib acc in
          let pu = template_instance ?universe_context env sigma mind xs pu in
          let pu =
            extend_instance_for_inductive ?context:universe_context env mind pu
          in
          let () = remember_instance pu in
          let xs', acc = quote_terms quote_term acc env sigma xs in
          (Q.mkApp
             (Q.mkInd (quote_inductive' mind) (Q.quote_univ_instance pu))
             xs',
           acc)
        | Constr.Construct ((mind, c), pu) ->
          let () = remember_instance pu in
          let mib = Environ.lookup_mind (fst mind) (snd env) in
          let acc = add_inductive mind mib acc in
          let pu = template_instance ?universe_context env sigma mind xs pu in
          let pu =
            extend_instance_for_inductive ?context:universe_context env mind pu
          in
          let () = remember_instance pu in
          let xs', acc = quote_terms quote_term acc env sigma xs in
          (Q.mkApp
             (Q.mkConstruct
                (quote_inductive' mind, Q.quote_int (c - 1))
                (Q.quote_univ_instance pu))
             xs',
           acc)
        | _ ->
          let f', acc = quote_term acc env sigma f in
          let xs', acc = quote_terms quote_term acc env sigma xs in
          (Q.mkApp f' xs', acc)
        end

      | Constr.Const (c,pu) ->
        let () = remember_instance pu in
        let kn = Constant.canonical c in
        (* Quote the declaration first so that, if its abstract context was
           extended with extra bound levels, [extend_instance_for_decl] can
           supply them here. *)
        let acc = add_constant kn acc in
        let pu = extend_instance_for_decl ?context:universe_context env kn pu in
        let () = remember_instance pu in
        (Q.mkConst (Q.quote_kn kn) (Q.quote_univ_instance pu), acc)

      | Constr.Construct ((mind,c),pu) ->
        let () = remember_instance pu in
        let mib = Environ.lookup_mind (fst mind) (snd env) in
        let acc = add_inductive mind mib acc in
        let pu =
          template_instance ?universe_context env sigma mind [||] pu
        in
        let pu =
          extend_instance_for_inductive ?context:universe_context env mind pu
        in
        let () = remember_instance pu in
        (Q.mkConstruct
           (quote_inductive' mind, Q.quote_int (c - 1))
           (Q.quote_univ_instance pu),
         acc)

      | Constr.Ind (mind,pu) ->
        let () = remember_instance pu in
        let mib = Environ.lookup_mind (fst mind) (snd env) in
        let acc = add_inductive mind mib acc in
        let pu =
          template_instance ?universe_context env sigma mind [||] pu
        in
        let pu =
          extend_instance_for_inductive ?context:universe_context env mind pu
        in
        let () = remember_instance pu in
        (Q.mkInd (quote_inductive' mind) (Q.quote_univ_instance pu), acc)

      | Constr.Case (ci,u,pars, ((predctx, pred), relevance), iv, discr, brs) ->
        let () = remember_instance u in
        let mind = ci.Constr.ci_ind in
        let mib = Environ.lookup_mind (fst mind) (snd env) in
        let () = check_case_shape mind mib predctx brs in
        let acc = add_inductive mind mib acc in
        let ind = Q.quote_inductive (Q.quote_kn (Names.MutInd.canonical (fst mind)),
                                      Q.quote_int (snd mind)) in
        let npar = Q.quote_int ci.Constr.ci_npar in
        let q_relevance = Q.quote_relevance relevance in
        let acc, q_pars = CArray.fold_left_map (fun acc par -> let (qt, acc) = quote_term acc env sigma par in acc, qt) acc pars in
        let pu =
          template_instance ?universe_context ~canonical:true env sigma mind
            pars u
        in
        let pu =
          extend_instance_for_inductive ?context:universe_context env mind pu
        in
        let () = remember_instance pu in
        let qu = Q.quote_univ_instance pu in
        let pctx = CaseCompat.case_predicate_context (snd env) ci u pars predctx in
        let qpctx = quote_name_annots predctx in
        let (qpred,acc) = quote_term acc (push_rel_context pctx env) sigma pred in
        let (qdiscr,acc) = quote_term acc env sigma discr in
        let cbrs = CaseCompat.case_branches_contexts (snd env) ci u pars brs in
        let (branches,acc) =
          CArray.fold_left2 (fun (bodies,acc) (brnas, brctx, bbody) narg ->
            let (qbody,acc) = quote_term acc (push_rel_context brctx env) sigma bbody in
            let qctx = quote_name_annots brnas in
              ((qctx, qbody) :: bodies, acc))
          ([],acc) cbrs ci.Constr.ci_cstr_nargs in
        (* A case on a coinductive whose return type mentions the scrutinee (variable 1 of
           the return type, under the indices) may not unfold a cofixpoint in PCUIC; every
           other case may. *)
        (* Trusted (part of the quoter, outside the verified kernel). Setting this flag
           wrong cannot make the checker unsound: a dependent match on a coinductive with
           the flag set is ill-typed, so the checker refuses it; the flag only lets the
           checker ACCEPT a dependent match. A flag set to false where true was sound
           does change what the checker rejects, in the safe direction: a cofixpoint no
           longer unfolds under that match, so a conversion that needed the unfolding is
           refused. That is a completeness cost, not an unsoundness. *)
        let cofix_nondep =
          not (mib.Declarations.mind_finite == Declarations.CoFinite)
          || Vars.noccurn 1 pred
        in
        (Q.mkCase (ind, npar, q_relevance, cofix_nondep) (qu, q_pars, qpctx, qpred) qdiscr (List.rev branches), acc)

      | Constr.Fix fp -> quote_fixpoint acc env sigma fp
      | Constr.CoFix fp -> quote_cofixpoint acc env sigma fp
      | Constr.Proj (p,_,c) ->
         let ind = quote_inductive' (Projection.inductive p) in
         let pars = Q.quote_int (Projection.npars p) in
         let arg  = Q.quote_int (Projection.arg p)   in
         let p' = Q.quote_proj ind pars arg in
         let t', acc = quote_term acc env sigma c in
         let mib = Environ.lookup_mind (fst (Projection.inductive p)) (snd env) in
         (Q.mkProj p' t', add_inductive (Projection.inductive p) mib acc)
      | Constr.Int i -> (Q.mkInt (Q.quote_int63 i), acc)
      | Constr.Float f -> (Q.mkFloat (Q.quote_float64 f), acc)
      | Constr.String s -> (Q.mkString (Q.quote_pstring s), acc)
      | Constr.Meta _ -> failwith "Meta not supported by TemplateRocq"
      | Constr.Array (u, ar, def, ty) ->
        let () = remember_instance u in
        let u = match UVars.Instance.to_array u with (_, [| u |]) -> u | _ -> assert false in
        let def', acc = quote_term acc env sigma def in
        let ty', acc = quote_term acc env sigma ty in
        let acc, arr' = CArray.fold_left_map (fun acc t -> let t', acc = quote_term acc env sigma t in acc, t') acc ar in
        Q.mkArray (Q.quote_univ_level u) arr' ~default:def' ~ty:ty', acc
      in
      let expanded =
        match universe_context with
        | None -> None
        | Some _ ->
          match Constr.kind trm with
          | Constr.App (f, xs) -> eta_expand_template_partial (snd env) sigma f xs
          | Constr.Ind _ | Constr.Construct _ ->
            eta_expand_template_partial (snd env) sigma trm [||]
          | _ -> None
      in
      match expanded with
      | Some expanded -> quote_term acc env sigma expanded
      | None -> aux acc env trm
    and quote_recdecl (acc : 'a) env sigma b (ns,ts,ds) =
      let ctxt =
        CArray.map2_i (fun i na t -> (Context.Rel.Declaration.LocalAssum (na, Vars.lift i t))) ns ts in
      let envfix = push_rel_context (CArray.rev_to_list ctxt) env in
      let ns' = Array.map quote_binder ns in
      let b' = Q.quote_int b in
      let ts', acc = quote_terms quote_term acc env sigma ts in
      let ds', acc = quote_terms quote_term acc envfix sigma ds in
      ((b',(ns',ts',ds')), acc)
    and quote_fixpoint acc env sigma ((a,b),decl as fix) =
      (* The translation eta-expands a partial template application, which can make a
         fixpoint body a lambda where the kernel finds none.  The kernel reads the
         number of leading lambdas of each body, after whd_all, only in
         [Inductive.inductive_of_mutfix], which needs [rarg + 1] of them; PCUIC checks only
         that a body is a lambda.  So the translation runs that check on the original
         kernel term, with guard checking off and any elimination allowed (SafeCheck
         assumes the guard condition on this path).  The kernel ran it on every
         declaration it typed, so a declaration it typed is not refused here.  A functor
         application and an [Include] are not retyped: the kernel checks the argument's
         subtyping, which compares bodies up to eta, and substitutes, so a fixpoint whose
         leading lambdas come from unfolding a parameter's definition can be eta-short
         after the substitution and is refused here.  No evar
         handler is passed: a quotation with a universe context is made only by SafeCheck,
         whose term comes from [EConstr.to_constr], which refuses undefined evars, and
         whose declarations come from the global environment, which holds no evars; so the
         default handler, which fails on an evar, is never reached. *)
      let () =
        match universe_context with
        | None -> ()
        | Some _ ->
          (current_dependencies ()).qd_retypes <- true;
          let kenv = snd env in
          let kenv =
            Environ.set_typing_flags
              { (Environ.typing_flags kenv) with Declarations.check_guarded = false } kenv
          in
          Inductive.check_fix ~elim_to:(fun _ _ -> true) kenv fix
      in
      let a' = Array.map Q.quote_int a in
      let (b',decl'),acc = quote_recdecl acc env sigma b decl in
      (Q.mkFix ((a',b'),decl'), acc)
    and quote_cofixpoint acc env sigma (a,(_, ts, _ as decl)) =
      let arities = cofixpoint_arities ts in
      let qarities = Array.map Q.quote_int arities in
      let (a',decl'),acc = quote_recdecl acc env sigma a decl in
      (Q.mkCoFix ((qarities,a'),decl'), acc)
    and quote_minductive_type (acc : 'a) env sigma (t : MutInd.t) mib =
      let uctx = get_abstract_inductive_universes mib.Declarations.mind_universes in
      let inst = UVars.UContext.instance uctx in
      (* Only a quotation with a universe context translates template
         inductives; any other quotes them as the kernel stores them. *)
      let mind_template =
        match universe_context with
        | None -> None
        | Some _ -> mib.Declarations.mind_template
      in
      let template_substitution, output_instance, quoted_universes, base_auctx =
        match mind_template with
        | None ->
          let base_auctx =
            match mib.Declarations.mind_universes with
            | Declarations.Polymorphic auctx -> Some auctx
            | Declarations.Monomorphic -> None
          in
          None, inst,
          quote_universes_decl mib.Declarations.mind_universes None,
          base_auctx
        | Some template ->
          let substitution, instance = template_inverse_substitution template in
          let auctx = named_template_context template in
          Some substitution, instance,
          Q.mkPolymorphic_ctx
            (Q.quote_abstract_univ_context auctx),
          Some auctx
      in
      let substitute_constr term =
        match template_substitution with
        | None -> term
        | Some substitution -> Vars.subst_univs_level_constr substitution term
      in
      let substitute_context context =
        match template_substitution with
        | None -> context
        | Some substitution ->
          Vars.subst_univs_level_context substitution context
      in
      let substitute_sort sort =
        match template_substitution with
        | None -> sort
        | Some substitution ->
          UVars.subst_sort_level_sort substitution sort
      in
      let indtys =
        (CArray.map_to_list (fun oib ->
           let ty =
             substitute_constr
               (Inductive.type_of_inductive ((mib,oib),inst))
           in
           (Context.Rel.Declaration.LocalAssum
              (Context.annotR (Names.Name oib.mind_typename), ty)))
          mib.mind_packets)
      in
      let envind = push_rel_context (List.rev indtys) env in
      let ref_name = Q.quote_kn (MutInd.canonical t) in
      let ntyps = Array.length mib.mind_packets in
      let (ls,acc) =
        List.fold_left (fun (ls,acc) oib ->
          let named_ctors =
            CList.combine3
              (Array.to_list oib.mind_consnames)
              (Array.to_list oib.mind_nf_lc)
              (Array.to_list oib.mind_consnrealargs)
          in
          let indty =
            substitute_constr
              (Inductive.type_of_inductive ((mib,oib),inst))
          in
          let indices, pars =
            let ctx = substitute_context oib.mind_arity_ctxt in
            CList.chop (List.length ctx - List.length mib.mind_params_ctxt) ctx
          in
          let indices, acc = quote_rel_context quote_term acc (push_rel_context pars env) sigma indices in
          let indty, acc = quote_term acc env sigma indty in
          let indsort =
            quote_sort_with_template ?universe_context env
              (substitute_sort (inductive_sort oib))
          in
          let (reified_ctors,acc) =
            List.fold_left (fun (ls,acc) (nm,(ctx, ty),ar) ->
              let ctx = substitute_context ctx in
              let ty = substitute_constr ty in
              let ty = Term.it_mkProd_or_LetIn ty ctx in
              let ty = Inductive.abstract_constructor_type_relatively_to_inductive_types_context ntyps t ty in
              let ctx, concl = Term.decompose_prod_decls ty in
              let argctx, parsctx =
                CList.chop (List.length ctx - List.length mib.mind_params_ctxt) ctx
              in
              let envcstr = push_rel_context parsctx envind in
              let qargctx, acc = quote_rel_context quote_term acc envcstr sigma argctx in
              let qindices, acc =
                let hd, args = Constr.decompose_app concl in
                let pars, args = CArray.chop mib.mind_nparams args in
                let envconcl = push_rel_context argctx envcstr in
                quote_terms quote_term acc envconcl sigma args
              in
              let (ty,acc) = quote_term acc envind sigma ty in
              ((Q.quote_ident nm, qargctx, Array.to_list qindices, ty, Q.quote_int ar) :: ls, acc))
              ([],acc) named_ctors
          in
          let projs, acc =
            match mib.Declarations.mind_packets with
            (* TODO handle mutual records *)
            | [| { mind_record = PrimRecord { id; projections ; relevances; tys ; has_eta = _ } } |] ->
                let ctxwolet =
                  substitute_context
                    (Vars.smash_rel_context mib.mind_params_ctxt)
                in
                let indty =
                  Constr.mkApp (Constr.mkIndU ((t,0),output_instance),
                    Context.Rel.instance Constr.mkRel 0 ctxwolet)
                in
                let indbinder =
                  Context.Rel.Declaration.LocalAssum
                    (Context.annotR (Names.Name id),indty)
                in
                let envpars = push_rel_context (indbinder :: ctxwolet) env in
                let ps, acc =
                  CArray.fold_right3 (fun proj ty rel (ls,acc) ->
                    let ty, acc =
                      quote_term acc envpars sigma (substitute_constr ty)
                    in
                    let na = Q.quote_ident (Names.Label.to_id proj) in
                    let rel = Q.quote_relevance rel in
                    ((na, rel, ty) :: ls, acc)) projections tys relevances ([],acc)
                in ps, acc
            | _ -> [], acc
          in
          (* TODO quote the real squash data instead of approximating with a quality or set *)
          let kelim = match oib.Declarations.mind_squashed with
            | None -> UnivGen.QualityOrSet.qtype
            | Some _ -> UnivGen.QualityOrSet.of_sort oib.mind_sort
          in
          let sf = Q.quote_sort_quality_or_set kelim in
            (Q.quote_ident oib.mind_typename, indices, indsort, indty, sf,
             (List.rev reified_ctors), projs, Q.quote_relevance oib.mind_relevance) :: ls, acc)
        ([],acc) (Array.to_list mib.mind_packets)
      in
      let nparams = Q.quote_int mib.Declarations.mind_nparams in
      let paramsctx, acc =
        quote_rel_context quote_term acc env sigma
          (substitute_context mib.Declarations.mind_params_ctxt)
      in
      (* Every bound level of a polymorphic declaration, template-translated or
         not, is below the program's top level, which a canonical instance
         ([template_instance ~canonical:true]) needs. *)
      let constrain auctx =
        match universe_context with
        | Some { top_level = Some top; _ } -> constrain_below_top top auctx
        | _ -> auctx
      in
      let uctx =
        match base_auctx, read_local_scope () with
        | Some auctx, Some scope when scope.ls_next > 0 ->
          let new_auctx = constrain (extend_abstract_context auctx scope) in
          extended_inductives :=
            Names.KerName.Map.add (MutInd.canonical t)
              (List.rev scope.ls_exprs) !extended_inductives;
          Q.mkPolymorphic_ctx (Q.quote_abstract_univ_context new_auctx)
        | Some auctx, _ ->
          Q.mkPolymorphic_ctx (Q.quote_abstract_univ_context (constrain auctx))
        | None, _ -> quoted_universes
      in
      let var =
        match mind_template with
        | Some template ->
          (* Template universes are irrelevant for conversion in the kernel
             (kernel/indTyping.ml treats them as irrelevant).  Translating the
             inductive as universe-polymorphic therefore requires Irrelevant
             variance on every template level, so that two occurrences with
             different template instances stay convertible in PCUIC (e.g.
             list@{BinList.21} A vs list@{List.21} A). *)
          let { UVars.quals = _; UVars.univs } =
            UVars.AbstractContext.names template.template_context
          in
          let template_variances =
            CList.map
              (fun _ -> Q.quote_variance UVars.Variance.Irrelevant)
              (Array.to_list univs)
          in
          let extra_variances =
            match read_local_scope () with
            | Some scope ->
              Array.to_list
                (Array.make scope.ls_next
                   (Q.quote_variance UVars.Variance.Irrelevant))
            | None -> []
          in
          Some (template_variances @ extra_variances)
        | None ->
          Option.map
            (fun (_qvar, uvar) -> CArray.map_to_list Q.quote_variance uvar)
            mib.Declarations.mind_variance
      in
      let bodies = List.map Q.mk_one_inductive_body (List.rev ls) in
      let finite = Q.quote_mind_finiteness mib.Declarations.mind_finite in
      let mind = Q.mk_mutual_inductive_body finite nparams paramsctx bodies uctx var in
      ref_name, Q.mk_inductive_decl mind, acc
    in ((fun acc env -> quote_term acc (false, env)),
        (fun acc env t mib ->
        quote_minductive_type acc (false, env) t mib))

  let quote_term env sigma trm =
    let (fn,_) = quote_term_remember (fun _ () -> ()) (fun _ _ () -> ()) in
    fst (fn () env sigma trm)



  let test_upper_bound_timeout env =
    let graph = UGraph.set_type_in_type false (read_universe_graph env) in
    let context = make_template_universe_context () in
    let level = fresh_template_level graph context in
    let definitions =
      Univ.Level.Map.add level Univ.Universe.type0 Univ.Level.Map.empty
    in
    match
      Control.timeout 1.
        (fun () ->
           fresh_template_upper_bounds
             (fun _ _ _ -> raise Control.Timeout)
             graph
             (Univ.Level.Set.singleton Univ.Level.set)
             definitions
             Univ.UnivConstraints.empty)
        ()
    with
    | Error _ -> true
    | Ok _ -> false

  let quote_mind_decl env sigma trm mib =
    let (_,fn) = quote_term_remember (fun _ () -> ()) (fun _ _ () -> ()) in
    let (_, indd, _) = fn () env sigma trm mib in indd

  type defType =
    Ind of Names.inductive * mutual_inductive_body
  | Const of KerName.t

  (* [~translate_template:true] gives PCUIC a universe-polymorphic inductive in
     place of each template-polymorphic one (see [quote_term_remember]), as
     SafeCheck needs.  By default the program is the kernel's own syntax, which
     [tmQuoteRec], [MetaRocq Quote Recursively] and the erasure plugin return
     and which unquoting expects.

     [~implementation_view:true], SafeCheck's only, gives each sealed
     module's constants with their implementation and a check declaration
     each ([Implementation], [View]).  By default the program gives the global
     environment's declarations. *)
  let quote_term_rec ?after_declaration_state ?(translate_template = false) ?(implementation_view = false) ~bypass ~opaque_access ?(with_universes=true) ?(with_restriction=true) env sigma trm =
    (* The implementation view's preparation resolves every declaration the
       term reaches and makes the one environment every term is then quoted
       over ([View.prepare]).  Without it, the term is quoted over [env] and
       each declaration over the global environment. *)
    let implementation =
      if implementation_view then Some (View.prepare ~bypass ~opaque_access env trm)
      else None
    in
    let quoting_env, trm =
      match implementation with
      | None -> env, trm
      | Some ip -> ip.View.env, ip.View.root
    in
    let visited_terms = ref Names.KNset.empty in
    let visited_types = ref Mindset.empty in
    let universes =
      ref (match implementation with
          | None -> Univ.Level.Set.empty
          | Some ip -> ip.View.levels)
    in
    let constants = ref [] in
    (* The operations of the declarations this quotation reaches, newest
       first: one entry per bodiless [Primitive] declaration whose kernel
       operation is in the table. *)
    let prim_ops = ref [] in
    let template_defaults = ref Univ.Level.Set.empty in
    let template_universe_context = make_template_universe_context () in
    let universe_context =
      if translate_template then Some template_universe_context else None
    in
    let () =
      current_declaration_state :=
        { ds_name = "<toplevel>";
          ds_scope = None;
          ds_dependencies = new_quote_dependencies Environ.empty_env;
          ds_in_progress = Names.KNset.empty };
      extended_constants := Names.KerName.Map.empty;
      extended_inductives := Names.KerName.Map.empty;
      if translate_template then
        template_universe_context.top_level <-
          Some (fresh_template_level (read_universe_graph env)
                  template_universe_context)
    in
    let top = template_universe_context.top_level in
    let constrain auctx =
      match top with
      | Some top -> constrain_below_top top auctx
      | None -> auctx
    in
    (* Quote declaration [kn] with [f], from a fresh dependency root: what the
       declaration reads is not a dependency of the subterm whose quotation
       reached it.  While [f] runs, [kn] is in progress, so a subterm referring
       to it is not cached (see [quote_dependencies.qd_unstable]). *)
    let quote_declaration kn f =
      let state = !current_declaration_state in
      with_declaration_state
        { state with
          ds_dependencies = new_quote_dependencies Environ.empty_env;
          ds_in_progress = Names.KNset.add kn state.ds_in_progress }
        f
    in
    let run_after_declaration_state () =
      Option.iter (fun f -> f ()) after_declaration_state
    in
    (* The environment and evar map a declaration's terms are quoted over: the
       view's one environment, else the global environment. *)
    let declaration_env =
      match implementation with
      | None -> (fun () -> let env = Global.env () in env, Evd.from_env env)
      | Some ip -> let sigma = Evd.from_env ip.View.env in (fun () -> ip.View.env, sigma)
    in
    let quote_failure part kn e =
      match implementation with
      | None ->
        Feedback.msg_debug (str "Exception raised while checking " ++ str part ++ str " of " ++ KerName.print kn);
        raise e
      | Some _ -> Implementation.declaration_failure part kn e
    in
    let constant_scope = function
      | Declarations.Polymorphic auctx ->
        Some { ls_n_orig = snd (UVars.AbstractContext.size auctx);
               ls_memo = Univ.Universe.Map.empty;
               ls_definitions = [||];
               ls_exprs = [];
               ls_constraints = Univ.UnivConstraints.empty;
               ls_next = 0 }
      | Declarations.Monomorphic -> None
    in
    let quoted_constant_universes const_universes =
      match const_universes, read_local_scope () with
      | Declarations.Polymorphic auctx, Some scope when scope.ls_next > 0 ->
        (* Extend this declaration's abstract universe context with the
           fresh bound levels introduced for its algebraic template
           instances, and their lower-bound constraints. *)
        let repr = UVars.AbstractContext.repr auctx in
        let { UVars.quals; UVars.univs } =
          UVars.AbstractContext.names auctx
        in
        let extra =
          Array.init scope.ls_next
            (fun k ->
               Names.Name
                 (Names.Id.of_string ("template_alg" ^ string_of_int k)))
        in
        let new_univs = Array.append univs extra in
        let new_pcon =
          Univ.UnivConstraints.fold
            (fun cstr pcon -> PConstraints.add_univ cstr pcon)
            scope.ls_constraints
            (UVars.UContext.constraints repr)
        in
        let new_auctx =
          UVars.AbstractContext.make
            { UVars.quals; UVars.univs = new_univs } new_pcon
        in
        Q.mkPolymorphic_ctx
          (Q.quote_abstract_univ_context (constrain new_auctx))
      | Declarations.Polymorphic auctx, _ ->
        Q.mkPolymorphic_ctx
          (Q.quote_abstract_univ_context (constrain auctx))
      | _ -> quote_universes_decl const_universes None
    in
    (* Declaration [name]'s state, with its universe [scope]; then the test
       hook [after_declaration_state]. *)
    let install_declaration_state name scope =
      let state = !current_declaration_state in
      current_declaration_state := { state with ds_name = name; ds_scope = scope };
      run_after_declaration_state ()
    in
    (* A term of declaration [kn] ([part] names it in an error), quoted over the
       declaration's environment; its universe levels are kept. *)
    let quote_declaration_term quote_term acc part kn term =
      universes := Univ.Level.Set.union (Vars.universes_of_constr term) !universes;
      let denv, dsigma = declaration_env () in
      try quote_term acc denv dsigma term with e -> quote_failure part kn e
    in
    (* The quoted universe context of the constant [kn] just quoted, its
       template extension recorded for its uses ([extended_constants]). *)
    let constant_universes kn const_universes =
      let uctx = quoted_constant_universes const_universes in
      (match read_local_scope () with
       | Some scope when scope.ls_next > 0 ->
         extended_constants :=
           Names.KerName.Map.add kn (List.rev scope.ls_exprs) !extended_constants
       | _ -> ());
      uctx
    in
    (* The check declaration of a constant [kn] that a signature states
       ([Implementation.check_declaration]), added to the program after [kn]
       and after each declaration that its type and body name.  It is quoted
       as a constant is: its state installed (and the test hook run), its
       template extension recorded. *)
    let quote_check_declaration quote_term kn impl signature =
      let check_kn = Implementation.check_name kn in
      quote_declaration check_kn @@ fun () ->
      let ty, body, relevance, check_universes =
        Implementation.check_declaration kn impl signature
      in
      install_declaration_state (Pp.string_of_ppcmds (KerName.print check_kn))
        (constant_scope check_universes);
      let qty, () = quote_declaration_term quote_term () "type" check_kn ty in
      let qbody, () = quote_declaration_term quote_term () "body" check_kn body in
      let uctx = constant_universes check_kn check_universes in
      let decl =
        Q.mk_constant_decl
          (Q.mk_constant_body qty (Some qbody) uctx (Q.quote_relevance relevance))
      in
      constants := (Q.quote_kn check_kn, decl) :: !constants
    in
    let add quote_term quote_type trm acc =
      match trm with
      | Ind ((mi,idx), mib) ->
        let t = mi in
        if Mindset.mem t !visited_types then ()
        else quote_declaration (MutInd.canonical mi) @@ fun () ->
          begin
            visited_types := Mindset.add t !visited_types;
            let original_universe_count =
              match (if translate_template then mib.Declarations.mind_template
                     else None),
                    mib.Declarations.mind_universes with
              | Some template, _ ->
                snd (UVars.AbstractContext.size template.template_context)
              | None, Declarations.Polymorphic auctx ->
                snd (UVars.AbstractContext.size auctx)
              | None, Declarations.Monomorphic -> 0
            in
            let scope =
              if Int.equal original_universe_count 0 then None
              else
                Some { ls_n_orig = original_universe_count;
                       ls_memo = Univ.Universe.Map.empty;
                       ls_definitions = [||];
                       ls_exprs = [];
                       ls_constraints = Univ.UnivConstraints.empty;
                       ls_next = 0 }
            in
            install_declaration_state (Pp.string_of_ppcmds (MutInd.print mi)) scope;
            let univs = universes_of_mib mib in
            let () = universes := Univ.Level.Set.union univs !universes in
            begin match mib.Declarations.mind_template with
            | None -> ()
            | Some template ->
              let _, defaults =
                UVars.Instance.to_array template.template_defaults
              in
              Array.iter
                (fun level ->
                   template_defaults :=
                     Univ.Level.Set.add level !template_defaults)
                defaults
            end;
            let (kn,d,acc) =
              try quote_type acc quoting_env sigma mi mib
              with e ->
                Feedback.msg_debug (str"Exception raised while checking " ++ MutInd.print mi);
                raise e
            in
            constants := (kn,d) :: !constants
          end
      | Const kn ->
        if Names.KNset.mem kn !visited_terms then ()
        else quote_declaration kn @@ fun () ->
          begin
            visited_terms := Names.KNset.add kn !visited_terms;
            let c = Names.Constant.make kn kn in
            let cd, prepared =
              match implementation with
              | None -> Environ.lookup_constant c env, None
              | Some ip ->
                match KerName.Map.find_opt kn ip.View.constants with
                | Some pc ->
                  (* Each declaration is quoted once: its prepared body is not
                     kept past this point. *)
                  ip.View.constants <- KerName.Map.remove kn ip.View.constants;
                  pc.View.pc_decl, Some pc
                | None -> Implementation.absent kn
            in
            install_declaration_state (Pp.string_of_ppcmds (KerName.print kn))
              (constant_scope cd.const_universes);
            let body = match cd.const_body with
              | Undef _ -> None
              | Primitive t ->
                  warn_primitive_turned_into_axiom (CPrimitives.to_string t);
                  (match prim_op_of_kernel t with
                   | Some op -> prim_ops := (Q.quote_kn kn, op) :: !prim_ops
                   | None -> ());
                  None
              | Symbol _ ->
                  warn_symbol_turned_into_axiom (Constant.debug_to_string c);
                  None
              | Def cs -> Some cs
              | OpaqueDef lc ->
                match prepared with
                | Some pc -> pc.View.pc_body
                | None -> if bypass then Some (force_opaque_proof opaque_access lc) else None
            in
            let tm, acc =
              match body with
              | None -> None, acc
              | Some tm ->
                let tm, acc = quote_declaration_term quote_term acc "body" kn tm in
                Some tm, acc
            in
            let ty, acc =
              (* The declaration's own type, as the kernel stores it: neither a
                 type inferred from the body, nor one whose universes this
                 code rewrites.  The checker is asked whether this body has
                 this declared type, and that is the question it must get.
                 Retyping assumes a well-typable input and checks nothing
                 (Rocq pretyping/retyping.mli), so an inferred type would hand
                 the checker a repaired declaration; a level substitution over
                 the declared type would restate the claim, and being keyed on
                 level identity it would also reach occurrences that have
                 nothing to do with the body's head.  Template inductives
                 inside the type are translated where they occur, by the same
                 instance inference as anywhere else. *)
              quote_declaration_term quote_term acc "type" kn cd.const_type
            in
            let rel = Q.quote_relevance cd.const_relevance in
            let uctx = constant_universes kn cd.const_universes in
            let cst_bdy = Q.mk_constant_body ty tm uctx rel in
            let decl = Q.mk_constant_decl cst_bdy in
            constants := (Q.quote_kn kn, decl) :: !constants;
            match prepared with
            | Some { View.pc_signature = Some signature; _ } ->
              quote_check_declaration quote_term kn cd signature
            | Some { View.pc_signature = None; _ } | None -> ()
          end
    in
    let (quote_rem,quote_typ) =
      let a = ref (fun _ _ _ -> assert false) in
      let b = ref (fun _ _ _ -> assert false) in
      let (x,y) =
	      quote_term_remember ?universe_context
          ~remember_universe_levels:(fun levels ->
            universes := Univ.Level.Set.union levels !universes)
          (fun x () -> add !a !b (Const x) ())
          (fun y mib () -> add !a !b (Ind (y, mib)) ())
      in
      a := x ;
      b := y ;
      (x,y)
    in
    let (tm, _) =
      try quote_rem () quoting_env sigma trm
      with Implementation.Declaration_failure message -> CErrors.user_err message
    in
    let decls = List.fold_right (fun (kn, d) acc -> Q.add_global_decl kn d acc) !constants (Q.empty_global_declarations ()) in
    let univs =
      if with_universes then
        if with_restriction then
          let univs =
            Univ.Level.Set.union (Vars.universes_of_constr trm) !universes
          in
          let univs =
            Univ.Level.Set.union univs template_universe_context.fresh_levels
          in
          let univs =
            Univ.Level.Set.filter
              (fun l -> Option.is_empty (Univ.Level.var_index l)) univs
          in
          match top with
          | None -> quote_ugraph ~kept:univs (read_universe_graph env)
          | Some top ->
          let template_constraints =
            Univ.Level.Set.fold
              (fun level constraints ->
                 Univ.UnivConstraints.add
                   (Univ.Level.set, Univ.UnivConstraint.Le, level)
                   constraints)
              !template_defaults
              template_universe_context.fresh_constraints
          in
          (* A fresh level [a] stands for the algebraic universe [D_a] it was
             minted for, and has only the lower bounds [c <= a] of its
             components.  Add its upper bounds: [a <= l] for each kept level
             or fresh level [l] with [D_a <= D_l] in the source graph, checked
             with type-in-type disabled ([D_l = l] for a kept level).  Under
             the valuation [v(a) = v(D_a)] each of them holds, so the
             extension stays conservative.  Without them PCUIC cannot derive
             what the kernel checks on [D_a] itself, such as a record field of
             sort [max(u, v)] below the record's sort [max(u, v, w)]
             (a record whose field sort is a strict sub-maximum). *)
          let template_constraints =
            let graph =
              UGraph.set_type_in_type false (read_universe_graph env)
            in
            fresh_template_upper_bounds UGraph.check_leq graph univs
              template_universe_context.fresh_definitions template_constraints
          in
          (* [top] is a new level with only incoming edges, so adding it keeps
             the graph acyclic: a conservative extension. *)
          let template_constraints =
            Univ.Level.Set.fold
              (fun level constraints ->
                 Univ.UnivConstraints.add
                   (level, Univ.UnivConstraint.Lt, top) constraints)
              (Univ.Level.Set.remove top
                 (Univ.Level.Set.add Univ.Level.set univs))
              template_constraints
          in
          let univs = Univ.Level.Set.add top univs in
          quote_ugraph ~kept:univs ~extra_constraints:template_constraints
            (read_universe_graph env)
        else quote_ugraph (read_universe_graph env)
      else
        (debug Pp.(fun () -> str"Skipping universes: ");
         time (Pp.str"Quoting empty universe context")
           (fun uctx -> Q.quote_contextset uctx) Univ.ContextSet.empty)
    in
    let retro =
      let retro = Environ.retroknowledge env in
      let quote_retro = Option.map (fun c -> Q.quote_kn (Names.Constant.canonical c)) in
      let pre =
        { Q.retro_int63 = quote_retro retro.Retroknowledge.retro_int63 ;
          Q.retro_float64 = quote_retro retro.Retroknowledge.retro_float64 ;
          Q.retro_string = quote_retro retro.Retroknowledge.retro_string ;
          Q.retro_array = quote_retro retro.Retroknowledge.retro_array ;
          Q.retro_ops = List.rev !prim_ops ;
          (* The kernel registers the pair of constructors [(true, false)];
             the quoted retroknowledge keeps their inductive, whose packet 0
             is read back positionally. *)
          Q.retro_bool =
            Option.map (fun ((ind, _), _) -> quote_inductive' ind)
              retro.Retroknowledge.retro_bool }
      in Q.quote_retroknowledge pre
    in
    let env = Q.mk_global_env univs decls retro in
    Q.mk_program env tm

  let test_declaration_state_restore ~opaque_access env sigma trm =
    let active_dependencies = ref None in
    let hook_ran = ref false in
    let after_declaration_state () =
      let state = !current_declaration_state in
      if String.equal state.ds_name "<toplevel>"
         || Option.is_empty state.ds_scope
         || Names.KNset.is_empty state.ds_in_progress
      then
        CErrors.user_err
          (str "Recursive quotation test hook ran before declaration state was installed.");
      hook_ran := true;
      active_dependencies := Some state.ds_dependencies;
      raise (Invalid_argument "Injected recursive declaration quotation failure.")
    in
    let failed =
      try
        ignore
          (quote_term_rec ~translate_template:true
             ~after_declaration_state
             ~bypass:true ~opaque_access ~with_universes:true env sigma trm);
        false
      with Invalid_argument _ -> true
    in
    let state = !current_declaration_state in
    let all_state_restored =
      failed
      && !hook_ran
      && String.equal state.ds_name "<toplevel>"
      && Option.is_empty state.ds_scope
      && Names.KNset.is_empty state.ds_in_progress
      && (match !active_dependencies with
          | Some active -> state.ds_dependencies != active
          | None -> false)
    in
    if not all_state_restored then false
    else
      (* A leaked scope would let a translating quotation outside any
         declaration mint a level for a bound-variable universe in it, instead
         of rejecting the universe. *)
      let universe =
        Univ.Universe.unrepr
          [Univ.Level.var 0, 0; Univ.Level.var 1, 0]
      in
      let bound_universe =
        Constr.mkSort (Sorts.make Sorts.Quality.qtype universe)
      in
      let quote, _ =
        quote_term_remember
          ~universe_context:(make_template_universe_context ())
          (fun _ () -> ()) (fun _ _ () -> ())
      in
      try
        ignore (quote () env sigma bound_universe);
        false
      with CErrors.UserError _ -> true
  let quote_rel_context env sigma ctx =
    fst (quote_rel_context (fun acc env sigma t -> (quote_term (snd env) sigma t, acc)) () ((), env) sigma ctx)

  let quote_one_ind envA envC (mi:Entries.one_inductive_entry) =
    let iname = Q.quote_ident mi.mind_entry_typename  in
    let arity = quote_term envA (Evd.from_env envA) mi.mind_entry_arity in
    let consnames = List.map Q.quote_ident (mi.mind_entry_consnames) in
    let constypes = List.map (quote_term envC (Evd.from_env envC)) (mi.mind_entry_lc) in
    (iname, arity, consnames, constypes)

  let quote_mind_params env (params: Constr.rel_context) =
    let qparams = quote_rel_context env (Evd.from_env env) params in
    (Environ.push_rel_context params env, qparams)

  let mind_params_as_types ((env,t):Environ.env*Constr.t) (params:Constr.rel_context) :
        Environ.env*Constr.t =
    (env, Term.it_mkProd_or_LetIn t params)

(*
  let empty_segment = Cooking.empty_cooking_info
  let quote_mut_ind env (mi:Declarations.mutual_inductive_body) =
   let t= Discharge.process_inductive empty_segment (Names.Cmap.empty,Names.Mindmap.empty) mi in
    let mf = Q.quote_mind_finiteness t.mind_entry_finite in
    let mp = (snd (quote_mind_params env (t.mind_entry_params))) in
    (* before quoting the types of constructors, we need to enrich the environment with the inductives *)
    let one_arities =
      List.map
        (fun x -> (x.mind_entry_typename,
                   snd (mind_params_as_types (env,x.mind_entry_arity) (t.mind_entry_params))))
        t.mind_entry_inds in
    (* env for quoting constructors of inductives. First push inductices, then params *)
    let envC = List.fold_left (fun env p -> Environ.push_rel (toDecl (Context.annotR (Names.Name (fst p)), None, snd p)) env) env (one_arities) in
    let envC = Environ.push_rel_context t.mind_entry_params envC in
    (* env for quoting arities of inductives -- just push the params *)
    let envA = Environ.push_rel_context t.mind_entry_params env in
    let is = List.map (quote_one_ind envA envC) t.mind_entry_inds in
    let uctx = quote_universes_entry t.mind_entry_universes in
    let variance = Option.map (CArray.map_to_list Q.quote_variance) t.mind_entry_variance in
    Q.quote_mutual_inductive_entry (mf, mp, is, uctx, variance) *)

  let quote_constant_body_aux bypass opaque_access env evm (cd : constant_body) =
    let ty = quote_term env evm cd.const_type in
    let body =
      match cd.const_body with
      | Undef _ -> None
      | Def cs -> Some (quote_term env evm cs)
      | OpaqueDef cs ->
        if bypass
        then Some (quote_term env evm (fst (Global.force_proof opaque_access cs)))
        else None
      | Primitive _ -> failwith "Primitive types not supported by TemplateRocq"
      | Symbol _ -> failwith "Symbols are not supported by TemplateRocq"
    in
    (ty, body)

  let quote_constant_body bypass opaque_access env evm cd =
    let ty, body = quote_constant_body_aux bypass opaque_access env evm cd in
    Q.mk_constant_body ty body (quote_universes_decl cd.const_universes None)
      (Q.quote_relevance cd.const_relevance)

  let quote_constant_entry bypass opaque_access env evm cd =
    let (ty, body) = quote_constant_body_aux bypass opaque_access env evm cd in
    let uctx = match cd.const_universes with
      | Polymorphic auctx -> Polymorphic_entry (UVars.AbstractContext.repr auctx)
      | Monomorphic -> Monomorphic_entry
    in
    let univs = quote_universes_entry uctx in
    match body with
    | None -> Q.quote_constant_entry (Right (Q.quote_parameter_entry ty univs))
    | Some body -> Q.quote_constant_entry (Left (Q.quote_definition_entry (Some ty) body univs))

  (* let quote_entry_aux bypass env evm (name:string) =
    let (dp, nm) = split_name name in
    match Nametab.locate (Libnames.make_qualid dp nm) with
    | Globnames.ConstRef c ->
      let cd = Environ.lookup_constant c env in
      (*CHANGE :  template polymorphism for definitions was removed.
                  See: https://github.com/coq/coq/commit/d9530632321c0b470ece6337cda2cf54d02d61eb *)
      Q.quote_entry (Left (quote_constant_entry bypass env evm cd))
    | Globnames.IndRef ni ->
      let c = Environ.lookup_mind (fst ni) env in (* FIX: For efficienctly, we should also export (snd ni)*)
      let miq = quote_mut_ind env c in
      Q.quote_entry (Right miq)
    | Globnames.ConstructRef _ -> raise Not_found (* FIX?: return the enclusing mutual inductive *)
    | Globnames.VarRef _ -> raise Not_found


  let quote_entry_of bypass env evm t =
    try Some (quote_entry_aux bypass env evm t)
    with Not_found -> None *)
end
