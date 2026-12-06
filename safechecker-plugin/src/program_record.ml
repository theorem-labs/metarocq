(* The listing of SafeCheck's program: the names under which
   [MetaRocq SafeCheck Bodyless], [MetaRocq SafeCheck Program] and the
   plugin's test commands list its declarations, and the program file that
   [MetaRocq SafeCheck Program] writes (requirement r8 of dispatch://BET-2429).
   g_metarocq_safechecker.mlg quotes the program and calls these functions;
   nothing here quotes or checks a term. *)

open Caml_bytestring
open Pp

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

(* The names of a comma-separated list; the empty string is the empty list. *)
let split_names names =
  List.filter (fun name -> not (String.equal name ""))
    (List.map String.trim (String.split_on_char ',' names))

let pr_names names = str "[" ++ prlist_with_sep (fun () -> str ", ") str names ++ str "]"

(* [MetaRocq Test SafeCheck Program c]: the program file that
   [MetaRocq SafeCheck Program] writes for [c], built in memory by the same
   writer, lists as [nobody] exactly [bodyless_constants]' names in their
   order, and none of its names holds an [@] or comes twice. *)
let test_program prog =
  let buffer = Buffer.create 4096 in
  write_program (Buffer.add_string buffer) prog;
  let fields = List.map (String.split_on_char '\t') (String.split_on_char '\n' (Buffer.contents buffer)) in
  let root = List.concat_map (function "root" :: name :: _ :: _ -> [name] | _ -> []) fields in
  let decls = List.concat_map (function ["decl"; _; name; flag; _] -> [name, flag] | _ -> []) fields in
  let names = root @ List.map fst decls in
  let nobody = List.filter_map (fun (name, flag) -> if String.equal flag "nobody" then Some name else None) decls in
  let bodyless = bodyless_constants prog in
  let with_at = List.filter (fun name -> String.contains name '@') names in
  let _, twice =
    List.fold_left
      (fun (seen, twice) name ->
         if CString.Set.mem name seen then seen, CString.Set.add name twice
         else CString.Set.add name seen, twice)
      (CString.Set.empty, CString.Set.empty) (List.map fst decls)
  in
  let twice = CString.Set.elements twice in
  if CList.equal String.equal nobody bodyless && CList.is_empty with_at && CList.is_empty twice then
    Feedback.msg_info (str "Program test passed: " ++ Pp.int (List.length decls) ++ str " declarations, nobody "
                       ++ pr_names nobody ++ str ".")
  else
    CErrors.user_err
      (str "The program file is not the expected one."
       ++ fnl () ++ str "nobody in the file: " ++ pr_names nobody
       ++ fnl () ++ str "bodyless_constants: " ++ pr_names bodyless
       ++ fnl () ++ str "names with an @: " ++ pr_names with_at
       ++ fnl () ++ str "names written twice: " ++ pr_names twice)

(* [MetaRocq Test SafeCheck Bodyless "<names>" c]: the program's constants
   with no body are exactly [names]. *)
let test_bodyless prog expected =
  let actual = bodyless_constants prog in
  let expected = split_names expected in
  let missing = CList.subtract String.equal expected actual in
  let unexpected = CList.subtract String.equal actual expected in
  if CList.is_empty missing && CList.is_empty unexpected then
    Feedback.msg_info (str "Bodyless test passed: " ++ pr_names actual ++ str ".")
  else
    CErrors.user_err
      (str "The program's constants with no body are not the expected ones."
       ++ fnl () ++ str "expected but with a body or absent: " ++ pr_names missing
       ++ fnl () ++ str "with no body but not expected: " ++ pr_names unexpected)

(* [MetaRocq Test SafeCheck Declares "<present>" "<absent>" c]: the program
   declares each name of [present] and none of [absent]. *)
let test_declares prog present absent =
  let declared = declared_names prog in
  let missing = CList.subtract String.equal (split_names present) declared in
  let forbidden = CList.intersect String.equal (split_names absent) declared in
  if CList.is_empty missing && CList.is_empty forbidden then
    Feedback.msg_info (str "Declares test passed.")
  else
    CErrors.user_err
      (str "The program's declarations are not the expected ones."
       ++ fnl () ++ str "required but not declared: " ++ pr_names missing
       ++ fnl () ++ str "declared but forbidden: " ++ pr_names forbidden)

(* Strip the current library prefix in both compiled and REPL quotations,
   including occurrences in copy suffixes.  The trace consists of generated
   names and fixed text, not arbitrary user input. *)
let normalize_trace prefix text =
  let length = String.length text and size = String.length prefix in
  let buffer = Buffer.create (String.length text) in
  let rec matches i j =
    j = size || (text.[i + j] = prefix.[j] && matches i (j + 1))
  in
  let rec copy i =
    if i < length then
      if size > 0 && i + size <= length && matches i 0 then copy (i + size)
      else begin Buffer.add_char buffer text.[i]; copy (i + 1) end
  in
  copy 0;
  Buffer.contents buffer

let test_renamings prefix expected lines =
  let lines = List.map (fun line -> normalize_trace prefix (Pp.string_of_ppcmds line)) lines in
  let expected =
    List.filter (fun line -> not (String.equal line ""))
      (List.map String.trim (String.split_on_char '|' expected))
  in
  let missing = List.filter (fun line -> not (List.mem line lines)) expected in
  let trace = str "Renamings:" ++ fnl () ++ prlist_with_sep fnl str lines in
  if CList.is_empty missing then Feedback.msg_info (trace ++ fnl () ++ str "Renamings test passed.")
  else CErrors.user_err
      (str "Renamings test failed; missing lines: " ++ pr_names missing ++ fnl () ++ trace)
