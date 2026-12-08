(* rocq-elpi: Coq terms as the object language of elpi                       *)
(* license: GNU Lesser General Public License Version 2.1 or later           *)
(* ------------------------------------------------------------------------- *)


open Elpi.API
open RawData

val coq : Ast.Scope.language
  
(* The context used to interpret Var("x") nodes in all the APIs below *)
val set_coq_ctx_hyps : State.t -> [> `Options ] Rocq_elpi_HOAS.conv_context * hyps -> State.t

(* [with_located_mode b state f] runs [f] with gterm2lp wrapping each subterm
   written by the user in (located T Loc) if [b] *)
val with_located_mode : bool -> State.t -> (State.t -> State.t * 'a * 'b) -> State.t * 'a * 'b

val under_ctx :
  Rocq_elpi_HOAS.annot_name -> term -> term option ->
  k:(depth:int -> State.t -> State.t * 'b * 'c) ->
  depth:int -> State.t -> State.t * 'b * 'c

(* gterm2lp and friends can be used both when building a query and at
   run time, e.g. by a builtin predicate *)
type base =
  | Query of Compile.program
  | Runtime of Compile.program

val gterm2lp :
  loc:Loc.t ->
  base:base -> 
  Glob_term.glob_constr ->
  depth:int -> State.t -> State.t * term
val gindparams2lp :
  loc:Loc.t ->
  base:base -> 
  Glob_term.glob_decl list ->
  k:(depth:int -> State.t -> State.t * term) ->
  depth:int -> State.t -> State.t * term
val garityparams2lp :
  loc:Loc.t ->
  base:base -> 
  Glob_term.glob_decl list ->
  k:(depth:int -> State.t -> State.t * term) ->
  depth:int -> State.t -> State.t * term
val garity2lp :
  loc:Loc.t ->
  base:base -> 
  Glob_term.glob_constr ->
  depth:int -> State.t -> State.t * term
val grecord2lp :
  loc:Loc.t ->
  base:base -> 
  name:string list * Names.Id.t ->
  constructorname:Names.Id.t option ->
  Glob_term.glob_constr ->
  (Glob_term.glob_constr * Rocq_elpi_HOAS.record_field_spec) list ->
  depth:int -> State.t -> State.t * term

val runtime_gterm2lp :
  loc:Loc.t ->
  base:Compile.program -> 
  Glob_term.glob_constr ->
  depth:int -> State.t -> term
  
(* Used for anti-quotations *)
[%%if coq = "9.0" || coq = "9.1" || coq = "9.2"]
val is_elpi_code_r : (Genarg.glob_generic_argument -> bool) ref
val get_elpi_code_r : (Genarg.glob_generic_argument -> Ast.Loc.t * string) ref
val is_elpi_code_appArg_r : (Genarg.glob_generic_argument -> bool) ref
val get_elpi_code_appArg_r : (Genarg.glob_generic_argument -> Ast.Loc.t * string list) ref
[%%else]
val elpi_code_tag : ((Ast.Loc.t * string) as 'a, 'a) GenConstr.tag
val elpi_code_appArg_tag : ((Ast.Loc.t * string list) as 'a, 'a) GenConstr.tag
[%%endif]

(* Hacks *)
val mk_restricted_name : int -> string
