(* The listing of SafeCheck's program: the names under which
   [MetaRocq SafeCheck Bodyless], [MetaRocq SafeCheck Program] and the
   plugin's test commands list its declarations, and the program file that
   [MetaRocq SafeCheck Program] writes (requirement r8 of dispatch://BET-2429).
   g_metarocq_safechecker.mlg quotes the program and calls these functions;
   nothing here quotes or checks a term. *)

open Caml_bytestring

let kername_string kn = caml_string_of_bytestring (Kernames.string_of_kername kn)

(* The name a declaration of the program is listed under: its own, except
   for the two kinds of declaration that the quoter's implementation view
   adds under a reserved name, which [Quoter.Implementation.listed_label]
   decodes.  A check declaration is listed under no name: it is no
   declaration of the user's program.  A renamed copy is listed under its
   original's name. *)
let listed_name ((mp, label) as kn : Kernames.kername) =
  let text = caml_string_of_bytestring label in
  match Quoter.Implementation.listed_label text with
  | None -> None
  | Some listed when listed == text -> Some kn
  | Some listed -> Some (mp, bytestring_of_caml_string listed)

(* Each declaration of the program under its listed name ([listed_name]) and
   that name printed, once, at its first appearance in the program's order. *)
let listed_declarations ((genv, _) : Ast0.Env.program) =
  let _, listed =
    List.fold_left
      (fun (seen, listed) (kn, decl) ->
         match listed_name kn with
         | None -> seen, listed
         | Some kn ->
           let name = kername_string kn in
           if CString.Set.mem name seen then seen, listed
           else CString.Set.add name seen, (kn, name, decl) :: listed)
      (CString.Set.empty, []) genv.Ast0.Env.declarations
  in
  List.rev listed

let has_body = function
  | Ast0.Env.ConstantDecl { Ast0.Env.cst_body = None; _ } -> false
  | Ast0.Env.ConstantDecl { Ast0.Env.cst_body = Some _; _ } | Ast0.Env.InductiveDecl _ -> true

(* The listed name of each constant of the program with no body, in the
   program's order. *)
let bodyless_constants prog =
  List.filter_map (fun (_, name, decl) -> if has_body decl then None else Some name)
    (listed_declarations prog)

(* The [string_of_kername] of each declaration of the program, reserved names
   included, in the program's order. *)
let declared_names ((genv, _) : Ast0.Env.program) =
  List.map (fun (kn, _) -> kername_string kn) genv.Ast0.Env.declarations

(* The program file of SafeCheck's program, written by [out] in the format of
   BET-2430's program record, byte for byte as its patch of the plugin writes
   it (theorem-labs/grading-tools,
   scripts/safecheck_join/patches/metarocq-66799c56-program-record.patch,
   sha256 d902f1a816a3fb2d11df34688a14debcd4388fb114f34945b6de1ca0b9ac0d54),
   whose code this is: the header line, the root, one [decl] line per
   declaration in the program's order (structured name, printed name, body
   flag, library), then [end] and the number of [decl] lines.  It differs from
   the patch in one way: each declaration is listed as [listed_declarations]
   lists it, so no check declaration is written, a renamed copy is written
   under its original's name, and no name holds an [@] or comes twice. *)
let program_dirpath dp =
  String.concat "." (List.rev_map caml_string_of_bytestring dp)

let rec write_program_modpath out = function
  | Kernames.MPfile dp ->
    let library = program_dirpath dp in
    out "F:";
    out library;
    library
  | Kernames.MPbound (dp, id, n) ->
    let library = program_dirpath dp in
    out "B:";
    out library;
    out ":";
    out (caml_string_of_bytestring id);
    out ":";
    out (string_of_int (Caml_nat.caml_int_of_nat n));
    library
  | Kernames.MPdot (mp, id) ->
    let library = write_program_modpath out mp in
    out "/D:";
    out (caml_string_of_bytestring id);
    library

let write_program_kername out (mp, label) =
  let library = write_program_modpath out mp in
  out "#";
  out (caml_string_of_bytestring label);
  library

let write_program out ((_, term) as prog : Ast0.Env.program) =
  out "bet2430-program 1\n";
  (match term with
   | Ast0.Coq_tConst (kn, _) ->
     out "root\t";
     out (kername_string kn);
     out "\t";
     ignore (write_program_kername out kn);
     out "\n"
   | _ -> out "root\t-\n");
  let count =
    List.fold_left
      (fun count (kn, name, decl) ->
         out "decl\t";
         let library = write_program_kername out kn in
         out "\t";
         out name;
         out "\t";
         out (if has_body decl then "body" else "nobody");
         out "\t";
         out library;
         out "\n";
         count + 1)
      0 (listed_declarations prog)
  in
  out "end\t";
  out (string_of_int count);
  out "\n"
