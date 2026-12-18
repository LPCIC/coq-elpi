(* rocq-elpi: Coq terms as the object language of elpi                       *)
(* license: GNU Lesser General Public License Version 2.1 or later           *)
(* ------------------------------------------------------------------------- *)

val synterp_hoas : Elpi.API.Setup.hoas_descriptor
val synterp_quotations : Elpi.API.Setup.quotations_descriptor
val synterp_state : Elpi.API.Setup.state_descriptor

val interp_hoas : Elpi.API.Setup.hoas_descriptor
val interp_quotations : Elpi.API.Setup.quotations_descriptor
val interp_state : Elpi.API.Setup.state_descriptor

val to_coq_loc : Elpi.API.Ast.Loc.t -> Loc.t
val of_coq_loc : Loc.t -> Elpi.API.Ast.Loc.t

val elpi_cat : CWarnings.category
val elpi_depr_cat : CWarnings.category

val err : ?loc:Elpi.API.Ast.Loc.t -> Pp.t -> 'a

(* the errors of the builtins of Rocq-Elpi (user errors) *)
val elpi_type_error : ?loc:Elpi.API.Ast.Loc.t -> string -> 'a
val elpi_anomaly : ?loc:Elpi.API.Ast.Loc.t -> string -> 'a

(* the warnings returned by the parser and the compiler of Elpi, emitted as
   Rocq warnings *)
val elpi_warnings : Elpi.API.Error.warning list -> unit
(* [with_warnings (x, errors, ws)] emits [ws] and returns [x], for a pass run
   with max_errors = 0 (the first error is raised, [errors] is empty) *)
val with_warnings : 'a * Elpi.API.Error.t list * Elpi.API.Error.warning list -> 'a
(* a parsed or compiled query: its warnings are emitted, its error is raised *)
val query_or_error : ('a, Elpi.API.Error.t) result * Elpi.API.Error.warning list -> 'a

(* Error.ElpiError, ParserError, Gramlib.Error and CLexer.Error (coq parser and lexer inside quotations) and Sys_error *)
val handle_elpi_compiler_errors :
  loc:Loc.t -> ?error_header:string -> (unit -> 'b) -> 'b

exception LtacFail of int * Pp.t
val ltac_fail_err : ?loc:Elpi.API.Ast.Loc.t -> int -> Pp.t -> 'a
val nYI : string -> 'a
val safe_destApp : Evd.evar_map ->
  EConstr.t -> (EConstr.t,EConstr.types,EConstr.ESorts.t, EConstr.EInstance.t, EConstr.ERelevance.t) Constr.kind_of_term * EConstr.t array
val mkGHole : Glob_term.glob_constr
val pp2string : (Format.formatter -> 'a -> unit) -> 'a -> string
val mkApp : depth:int -> Elpi.API.RawData.term -> Elpi.API.RawData.term list -> Elpi.API.RawData.term

val string_split_on_char : char -> string -> string list
val mk_gforall : Glob_term.glob_constr -> Glob_term.glob_decl list -> Glob_term.glob_constr
val mk_gfun : Glob_term.glob_constr -> Glob_term.glob_decl list -> Glob_term.glob_constr
val manual_implicit_of_binding_kind : Names.Name.t -> Glob_term.binding_kind -> (Names.Name.t * bool) option CAst.t
val manual_implicit_of_gdecl : Glob_term.glob_decl -> (Names.Name.t * bool) option CAst.t
val binding_kind_of_manual_implicit : (Names.Name.t * bool) option CAst.t -> Glob_term.binding_kind

val lookup_inductive : Environ.env -> Names.inductive -> Declarations.mutual_inductive_body * Declarations.one_inductive_body
val locate_gref : string -> Names.GlobRef.t
val locate_qualid : Libnames.qualid -> [ `Gref of Names.GlobRef.t | `Abbrev of Globnames.abbreviation ] option
val locate_simple_qualid : Libnames.qualid -> Names.GlobRef.t

val fold_elpi_term :
  (depth:int -> 'a -> Elpi.API.Data.term -> 'a) ->
    'a -> depth:int -> Elpi.API.RawData.view -> 'a

val uint63 : Uint63.t Elpi.API.Conversion.t
val float64 : Float64.t Elpi.API.Conversion.t
val projection : Names.Projection.t Elpi.API.Conversion.t
val pstring : Pstring.t Elpi.API.Conversion.t
val uint63c : Uint63.t Elpi.API.RawOpaqueData.cdata
val float64c : Float64.t Elpi.API.RawOpaqueData.cdata
val projectionc : Names.Projection.t Elpi.API.RawOpaqueData.cdata
val pstringc : Pstring.t Elpi.API.RawOpaqueData.cdata
type array_element_ty = Int | Float | Pstring | Array of array_element_ty
val pp_array_element_ty : array_element_ty -> string
type array_data = EConstr.t array * EConstr.t * array_element_ty
val parray : array_data Elpi.API.Conversion.t
val parrayc : array_data Elpi.API.RawOpaqueData.cdata

val pstring_of_string : string -> Pstring.t option
val string_of_pstring : Pstring.t -> string

val debug : CDebug.t
val elpitime : CDebug.t
val elpitime_flag : CDebug.flag

type clause_scope = Local | Regular | Global | SuperGlobal
val pp_scope : Format.formatter -> clause_scope -> unit

val list_map_acc : ('a -> 'b -> 'a * 'c) -> 'a -> 'b list -> 'a * 'c list

val pr_constr_expr : Environ.env -> Evd.evar_map -> Constrexpr.constr_expr -> Pp.t

val detype : ?keepunivs:bool -> Environ.env -> Evd.evar_map -> EConstr.t -> Glob_term.glob_constr
val detype_closed_glob : Environ.env -> Evd.evar_map -> Ltac_pretype.closed_glob_constr -> Glob_term.glob_constr

val detype_to_pattern : Environ.env -> Evd.evar_map -> EConstr.t -> Names.Id.Set.t * Pattern.constr_pattern

type qualified_name = string list

(* How command arguments are passed to Elpi: elaborated by Rocq, raw (just
   globalized), or raw with each subterm wrapped in (located T Loc) *)
type args_mode = Elaborated | Raw | RawLocated
val compare_qualified_name : qualified_name -> qualified_name -> int
val pr_qualified_name : qualified_name -> Pp.t
val show_qualified_name : qualified_name -> string
val pp_qualified_name : Format.formatter -> qualified_name -> unit

val option_map_acc : ('a -> 'b -> 'a * 'c) -> 'a -> 'b option -> 'a * 'c option
val option_map_acc2 : (Elpi.API.State.t -> 'b -> Elpi.API.State.t * 'c * Elpi.API.Conversion.extra_goals) -> Elpi.API.State.t -> 'b option -> Elpi.API.State.t * 'c option * Elpi.API.Conversion.extra_goals
val option_default : (unit -> 'a) -> 'a option -> 'a

val coq_version_parser : string -> int * int * int

val mp2path: Names.ModPath.t -> string list
val gr2path: Names.GlobRef.t -> string list

val eta_contract : Environ.env -> Evd.evar_map -> EConstr.t -> EConstr.t

val is_sync_anomaly : exn -> bool

val push_named : Constr.named_declaration -> Environ.env -> Environ.env

(** [remove_named_set ids env] removes [ids] from the named context of [env]
    (and resets its rel context) *)
val remove_named_set : Names.Id.Set.t -> Environ.env -> Environ.env

(** [split_section_named_context ~global_env ctx] splits the named
    context of an evar into its section part (the outermost section variables
    of [global_env]) and its proof part, both innermost first. A proof variable
    can have the same name of a cleared section variable, so names are not
    enough. *)
val split_section_named_context : global_env:Environ.env ->
  Environ.named_context_val -> EConstr.named_context * EConstr.named_context

(** The names of all the section variables in the context, wherever they are
    (not only the ones in the section part) *)
val section_decl_ids_of_named_context : global_env:Environ.env ->
  Environ.named_context_val -> Names.Id.Set.t

(** The names of the section part, innermost first *)
val section_ids_of_named_context : global_env:Environ.env ->
  Environ.named_context_val -> Names.Id.t list

val get_projection_constant : Environ.env -> Names.Projection.Repr.t -> Names.Constant.t

val prune_uvar : Elpi.API.State.t -> Elpi.API.FlexibleData.Elpi.t -> Elpi.API.RawData.term list -> Elpi.API.State.t * Elpi.API.Conversion.extra_goal
(** A fresh instance of a global, whose universes are added to the evar map *)
val fresh_global_instance : ?names:UVars.Instance.t -> rigid:Evd.rigid -> Environ.env ->
  Evd.evar_map -> Names.GlobRef.t -> Evd.evar_map * Constr.t
