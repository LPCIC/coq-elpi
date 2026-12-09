(* rocq-elpi: Coq terms as the object language of elpi                       *)
(* license: GNU Lesser General Public License Version 2.1 or later           *)
(* ------------------------------------------------------------------------- *)

open Elpi.API.RawData
open Rocq_elpi_utils
open Ltac_plugin.Tacinterp

type phase = Interp | Synterp | Both
type proof =
  | Begin of string option (* None = always, Some x only if #[x] present*)
  | End

module Cmd : sig

type raw_term = Constrexpr.constr_expr
type glob_term = Genintern.glob_constr_and_expr
type top_term = Ltac_plugin.Tacinterp.interp_sign * Genintern.glob_constr_and_expr

type raw_record_decl = Vernacentries.Preprocessed_Mind_decl.record
type glob_record_decl = Genintern.glob_sign * raw_record_decl
type top_record_decl = interp_sign * glob_record_decl

type raw_indt_decl = Vernacentries.Preprocessed_Mind_decl.inductive
type glob_indt_decl = Genintern.glob_sign * raw_indt_decl
type top_indt_decl = interp_sign * glob_indt_decl

[%%if coq = "9.0" || coq = "9.1"]
type raw_red_expr = Genredexpr.raw_red_expr
[%%else]
type raw_red_expr = Redexpr.raw_red_expr
[%%endif]

type raw_constant_decl = {
  name : qualified_name;
  atts : Attributes.vernac_flags;
  udecl : Constrexpr.universe_decl_expr option;
  typ : Constrexpr.local_binder_expr list * Constrexpr.constr_expr option;
  body : Constrexpr.constr_expr option;
  red : raw_red_expr option;
}

val pr_raw_constant_decl : Environ.env -> Evd.evar_map -> raw_constant_decl -> Pp.t
type glob_constant_decl = Genintern.glob_sign * raw_constant_decl
type top_constant_decl = interp_sign * glob_constant_decl

type raw_context_decl = Constrexpr.local_binder_expr list
type glob_context_decl = Genintern.glob_sign * raw_context_decl
type top_context_decl = interp_sign * glob_context_decl

type ('a,'b,'c,'d,'e) t =
  | Int : int            -> ('a,'b,'c,'d,'e) t
  | String : string      -> ('a,'b,'c,'d,'e) t
  | Term : 'a            -> ('a,'b,'c,'d,'e) t
  | RecordDecl : 'b      -> ('a,'b,'c,'d,'e) t
  | IndtDecl : 'c        -> ('a,'b,'c,'d,'e) t
  | ConstantDecl : 'd    -> ('a,'b,'c,'d,'e) t
  | Context : 'e         -> ('a,'b,'c,'d,'e) t

type raw  = (raw_term,  raw_record_decl,  raw_indt_decl,  raw_constant_decl,  raw_context_decl)  t
type glob = (glob_term, glob_record_decl, glob_indt_decl, glob_constant_decl, glob_context_decl) t
type top  = (top_term,  top_record_decl,  top_indt_decl,  top_constant_decl,  top_context_decl)  t

val pp_raw : Environ.env -> Evd.evar_map -> raw -> Pp.t
val pp_glob : Environ.env -> Evd.evar_map -> glob -> Pp.t
val pp_top : Environ.env -> Evd.evar_map -> top -> Pp.t

val glob : Genintern.glob_sign -> raw -> glob
val interp : interp_sign -> Environ.env -> Evd.evar_map -> glob -> top
val subst : Mod_subst.substitution -> glob -> glob
 
end

module Tac : sig

type raw_term = Constrexpr.constr_expr
type glob_term = Genintern.glob_constr_and_expr
type top_term = interp_sign * Genintern.glob_constr_and_expr

type raw_ltac_term = Constrexpr.constr_expr
type glob_ltac_term = Glob_term.glob_constr
type top_ltac_term = interp_sign * Names.Id.t

type raw_ltac_tactic = Ltac_plugin.Tacexpr.raw_tactic_expr
type glob_ltac_tactic = Ltac_plugin.Tacexpr.glob_tactic_expr
[%%if coq = "9.0" || coq = "9.1" || coq = "9.2"]
type top_ltac_tactic = Ltac_plugin.Tacinterp.value
[%%else]
type top_ltac_tactic = Ltac_plugin.Tacarg.tacvalue
[%%endif]

type ltac_ty = Int | String | Term | OpenTerm | List of ltac_ty

type ('a,'f,'t) t =
  | Int : int            -> ('a,'f,'t) t
  | String : string      -> ('a,'f,'t) t
  | Term : 'a            -> ('a,'f,'t) t
  | OpenTerm : 'a        -> ('a,'f,'t) t
  | LTac : ltac_ty * 'f  -> ('a,'f,'t) t
  | LTacTactic : 't      -> ('a,'f,'t) t

type raw =  (raw_term,  raw_ltac_term,  raw_ltac_tactic) t
type glob = (glob_term, glob_ltac_term, glob_ltac_tactic) t
type top =  (top_term,  top_ltac_term,  top_ltac_tactic) t

val subst : Mod_subst.substitution -> glob -> glob
val wit : (raw, glob, top) Genarg.genarg_type

end

val tac : Tac.top_ltac_tactic Elpi.API.Conversion.t
val is_ltac_tactic : Elpi.API.RawOpaqueData.t -> bool
val to_ltac_tactic : Elpi.API.RawOpaqueData.t -> Tac.top_ltac_tactic

(* for tactics *)
val in_elpi_tac :
  loc:Loc.t ->
  base:Rocq_elpi_glob_quotation.base ->
  depth:int ->
  ?calldepth:int -> 
  Rocq_elpi_HOAS.full Rocq_elpi_HOAS.conv_context ->
  hyps ->
  Evd.evar_map ->
  Elpi.API.State.t ->
  Tac.top ->
  Elpi.API.State.t * term list * Elpi.API.Conversion.extra_goals

(* for coercions *)
val in_elpi_tac_econstr :
  base:unit ->
  depth:int -> ?calldepth:int -> 
  Rocq_elpi_HOAS.full Rocq_elpi_HOAS.conv_context ->
  hyps ->
  Evd.evar_map ->
  Elpi.API.State.t ->
  EConstr.t ->
  Elpi.API.State.t * term list * Elpi.API.Conversion.extra_goals

(* for commands *)
val in_elpi_cmd :
  loc:Loc.t ->
  depth:int ->
  base:Rocq_elpi_glob_quotation.base ->
  ?calldepth:int -> 
  Rocq_elpi_HOAS.full Rocq_elpi_HOAS.conv_context ->
  Elpi.API.State.t ->
  mode:Rocq_elpi_utils.args_mode ->
  Cmd.top ->
  Elpi.API.State.t * term * Elpi.API.Conversion.extra_goals
val in_elpi_cmd_synterp :
  depth:int -> ?calldepth:int -> 
  Elpi.API.State.t ->
  Cmd.raw ->
  Elpi.API.State.t * term * Elpi.API.Conversion.extra_goals

type coq_arg = Cint of int | Cstr of string | Ctrm of EConstr.t | CLtac1 of Tac.top_ltac_tactic

val in_coq_arg :
  depth:int ->
  Rocq_elpi_HOAS.full Rocq_elpi_HOAS.conv_context ->
  Elpi.API.Data.constraints ->
  Elpi.API.State.t ->
  term ->
    Elpi.API.State.t * coq_arg * Elpi.API.Conversion.extra_goals

val ltac1_of_arg : coq_arg -> Ltac_plugin.Tacinterp.value

(* the global symbol tac, declared in coq-HOAS.elpi *)
val tacc : Elpi.API.RawData.constant

(* the global symbols declared in coq-arg-HOAS.elpi *)
val arg_hoas_constants : Elpi.API.RawData.constant list
val mainc : Elpi.API.RawData.constant
val main_interpc : Elpi.API.RawData.constant
val main_interp_proofc : Elpi.API.RawData.constant
val main_interp_qedc : Elpi.API.RawData.constant
val main_synterpc : Elpi.API.RawData.constant
val attributesc : Elpi.API.RawData.constant
