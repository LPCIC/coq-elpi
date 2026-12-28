(* rocq-elpi: Coq terms as the object language of elpi                       *)
(* license: GNU Lesser General Public License Version 2.1 or later           *)
(* ------------------------------------------------------------------------- *)

module API = Elpi.API
module E  = API.RawData
module CD = API.RawOpaqueData
module U  = API.Utils
module P  = API.RawPp
module S  = API.State
module F = API.FlexibleData
module A = API.Ast.Term

module C = Constr
module EC = EConstr
open Names
module G = GlobRef
open Rocq_elpi_utils

(* ************************************************************************ *)
(* ****************** HOAS of Coq terms and goals ************************* *)
(* See also coq-HOAS.elpi (terms)                                           *)
(* ************************************************************************ *)

(* {{{ CData ************************************************************** *)

type annot_name = (Name.t,EConstr.ERelevance.t) Context.pbinder_annot

(* names *)
let namein, naminc, isname, nameout, (name : annot_name API.Conversion.t) =
  let { CD.cin; cino; isc; cout }, name  = CD.declare {
    CD.name = "name";
    doc = "Name.Name.t: Name hints (in binders), can be input writing a name between backticks, e.g. `x` or `_` for anonymous. Important: these are just printing hints with no meaning, hence in elpi two name are always related: `x` = `y`";
    pp = (fun fmt (x : annot_name) ->
      Format.fprintf fmt "`%a:%a`"
        Pp.pp_with (Name.print @@ Context.binder_name x)
        Pp.pp_with ((function Sorts.Relevant -> Pp.str"r" | Sorts.Irrelevant -> Pp.str"i" | Sorts.RelevanceVar q -> Pp.str @@ Sorts.QVar.to_string q) @@ Evd.MiniEConstr.ERelevance.unsafe_to_relevance @@ Context.binder_relevance x)
        );
    compare = (fun _ _ -> 0);
    hash = (fun _ -> 0);
    hconsed = false;
    constants = [];
  } in
  cin, cino, isc, cout, name
;;
let in_elpi_name x = namein x
let in_elpiast_name ~loc x = A.mkOpaque ~loc @@ naminc x
let coq_language = ref API.Quotation.elpi_language
let set_coq coq = coq_language := coq
let name_of_name ~loc = function
  | { Context.binder_name = Names.Name.Anonymous } -> None
  | { Context.binder_name = Names.Name.Name id } -> Some (API.Ast.Name.from_string @@ Names.Id.to_string id, loc, !coq_language)

let is_coq_name ~depth t =
  match E.look ~depth t with
  | E.CData n -> isname n || (CD.is_string n && Id.is_valid (CD.to_string n))
  | _ -> false

(* engine prologue, to break ciclicity *)

type coq_engine = {
   global_env : Environ.env;
   sigma : Evd.evar_map; (* includes universe constraints *)
}
let pre_engine : coq_engine S.component option ref = ref None

(* universes *)

module UnivOrd = struct
  type t = Univ.Universe.t
  let compare = Univ.Universe.compare
  let show x = Pp.string_of_ppcmds (Univ.Universe.pr UnivNames.pr_level_with_global_universes x)
  let pp fmt x = Format.fprintf fmt "%s" (show x)
end
module UnivSet = U.Set.Make(UnivOrd)
module UnivMap = U.Map.Make(UnivOrd)
module UnivLevelOrd = struct
  type t = Univ.Level.t
  let compare = Univ.Level.compare
  let show x = Pp.string_of_ppcmds (UnivNames.pr_level_with_global_universes x)
  let pp fmt x = Format.fprintf fmt "%s" (show x)
end
module UnivLevelSet = U.Set.Make(UnivLevelOrd)
module UnivLevelMap = U.Map.Make(UnivLevelOrd)

(* map from Elpi evars and Coq's universe levels *)
module UM = F.Map(struct
  type t = Univ.Universe.t
  let compare = Univ.Universe.compare
  let show x = Pp.string_of_ppcmds @@ Univ.Universe.pr UnivNames.pr_level_with_global_universes x
  let pp fmt x = Format.fprintf fmt "%a" Pp.pp_with (Univ.Universe.pr UnivNames.pr_level_with_global_universes x)
end)

let um = S.declare_component ~name:"rocq-elpi:evar-univ-map" ~descriptor:interp_state
  ~pp:UM.pp ~init:(fun () -> UM.empty) ~start:(fun x -> x) ()


let constraint_leq u1 u2 =
  let open UnivProblem in
  ULe (u1, u2)

let constraint_eq u1 u2 =
  let open UnivProblem in
  ULe (u1, u2)

[%%if coq = "9.0" || coq = "9.1"]
let add_constraints state c = S.update (Option.get !pre_engine) state (fun ({ sigma } as x) ->
  { x with sigma = Evd.add_universe_constraints sigma c })
[%%else]
let add_constraints state c = S.update (Option.get !pre_engine) state (fun ({ sigma } as x) ->
  { x with sigma = Evd.add_constraints sigma c })
[%%endif]

[%%if coq = "9.0" || coq = "9.1"]
let add_universe_constraint state c =
  let open UnivProblem in
  try add_constraints state (Set.singleton c)
  with
  | UGraph.UniverseInconsistency p ->
      let sigma = (S.get (Option.get !pre_engine) state).sigma in
      Feedback.msg_debug
        (UGraph.explain_universe_inconsistency
          (Termops.pr_evd_qvar sigma)
          (Termops.pr_evd_level sigma)
           p);
      raise API.BuiltInPredicate.No_clause
  | Evd.UniversesDiffer | UState.UniversesDiffer ->
      Feedback.msg_debug Pp.(str"UniversesDiffer");
      raise API.BuiltInPredicate.No_clause
[%%elif coq = "9.2"]
let add_universe_constraint state c =
  let open UnivProblem in
  try add_constraints state (Set.singleton c)
  with
  | QGraph.(EliminationError (QualityInconsistency (Some printer, (k, q, q', e)))) ->
     Feedback.msg_debug
       (QGraph.explain_quality_inconsistency printer e);
     raise API.BuiltInPredicate.No_clause

  | UGraph.UniverseInconsistency p ->
      let sigma = (S.get (Option.get !pre_engine) state).sigma in
      Feedback.msg_debug
        (UGraph.explain_universe_inconsistency
          (Termops.pr_evd_qvar sigma)
          (Termops.pr_evd_level sigma)
           p);
      raise API.BuiltInPredicate.No_clause
  | Evd.UniversesDiffer | UState.UniversesDiffer ->
      Feedback.msg_debug Pp.(str"UniversesDiffer");
      raise API.BuiltInPredicate.No_clause
[%%else]
let add_universe_constraint state c =
  let open UnivProblem in
  try add_constraints state (Set.singleton c)
  with
  | QGraph.(EliminationError (QualityInconsistency (Some printer, (k, q, q', e)))) ->
     Feedback.msg_debug
       (QGraph.explain_quality_inconsistency printer e);
     raise API.BuiltInPredicate.No_clause

  | UGraph.UniverseInconsistency p ->
      let sigma = (S.get (Option.get !pre_engine) state).sigma in
      Feedback.msg_debug
        (UGraph.explain_universe_inconsistency
          (Evd.sort_printer sigma)
           p);
      raise API.BuiltInPredicate.No_clause
  | Evd.UniversesDiffer | UState.UniversesDiffer ->
      Feedback.msg_debug Pp.(str"UniversesDiffer");
      raise API.BuiltInPredicate.No_clause
[%%endif]

let new_univ_level_variable ?(flexible=false) state =
  S.update_return (Option.get !pre_engine) state (fun ({ sigma } as e) ->
    (* ~name: really mean the universe level is a binder as in Definition f@{x} *)
    let rigidity = if flexible then UState.univ_flexible_alg else UState.univ_rigid in
    let sigma, v = Evd.new_univ_level_variable ?name:None rigidity sigma in
    let u = Univ.Universe.make v in
    (*
    let sigma = Evd.add_universe_constraints sigma
        (UnivProblem.Set.singleton (UnivProblem.ULe (Sorts.set,Sorts.sort_of_univ u))) in
*)
    { e with sigma }, (v, u))

    
(* We patch data_of_cdata by forcing all output universes that
 * are unification variables to be a Coq universe variable, so that
 * we can always call Coq's API *)
let isuniv, univout, univino, (univ : Univ.Universe.t API.Conversion.t) =
  let { CD.cin = univin; cino = univino; isc = isuniv; cout = univout }, univ_to_be_patched = CD.declare {
    CD.name = "univ";
    doc = "universe level (algebraic: max, +1, univ.variable)";
    pp = (fun fmt x ->
      let s = Pp.string_of_ppcmds (Univ.Universe.pr UnivNames.pr_level_with_global_universes x) in
      Format.fprintf fmt "«%s»" s);
    compare = Univ.Universe.compare;
    hash = Univ.Universe.hash;
    hconsed = false;
    constants = [];
  } in
  (* turn UVars into fresh universes *)
  isuniv, univout, univino, { univ_to_be_patched with
  API.Conversion.readback = begin fun ~depth state t ->
    match E.look ~depth t with
    | E.UnifVar (b,args) ->
       let m = S.get um state in
       begin try
         let u = UM.host b m in
         state, u, []
       with Not_found ->
         (* flexible makes {{ Type }} = {{ Set }} also true when coq.unify-eq {{ Type }} {{ Set }} *)
         let state, (_,u) = new_univ_level_variable ~flexible:true state in
         let state = S.update um state (UM.add b u) in
         let state, prune_ev = prune_uvar state b args in
         state, u, [ prune_ev; API.Conversion.Unify(E.mkUnifVar b ~args state,univin u) ]
       end
    | _ -> univ_to_be_patched.API.Conversion.readback ~depth state t
  end
}


let islevel, levelout, universe_level_variable =
  let { CD.cin = levelin; isc = islevel; cout = levelout }, universe_level_variable_to_patch = CD.declare {
    CD.name = "univ.variable";
    doc = "universe level variable";
    pp = (fun fmt x ->
      let s = Pp.string_of_ppcmds (UnivNames.pr_level_with_global_universes x) in
      Format.fprintf fmt "«%s»" s);
    compare = Univ.Level.compare;
    hash = Univ.Level.hash;
    hconsed = false;
    constants = [];
  } in
  islevel, levelout, { universe_level_variable_to_patch with
  API.Conversion.readback = begin fun ~depth state t ->
    match E.look ~depth t with
    | E.UnifVar (b,args) ->
       let m = S.get um state in
       begin try
         let u = UM.host b m in
         state, Option.get @@ Univ.Universe.level u, []
       with Not_found ->
         let state, (l,u) = new_univ_level_variable state in
         let state = S.update um state (UM.add b u) in
         let state, prune_ev = prune_uvar state b args in
         state, l, [ prune_ev; API.Conversion.Unify(E.mkUnifVar b ~args state,levelin l) ]
       end
    | _ -> universe_level_variable_to_patch.API.Conversion.readback ~depth state t
  end
}

[%%if coq = "9.0" || coq = "9.1"]
type univ_cst = Univ.univ_constraint
type univ_csts = Univ.Constraints.t

let univ_lt = Univ.Lt
let univ_le = Univ.Le
let univ_eq = Univ.Eq
let univ_csts_of_list = Univ.Constraints.of_list
let univ_csts_to_list = Univ.Constraints.elements
let evd_merge_ctx_set rigid = Evd.merge_sort_context_set rigid
let subst_univs_constraints = Univ.subst_univs_level_constraints
let univs_of_csts = UVars.UContext.constraints
let mk_universe_decl univdecl_extensible_instance univdecl_extensible_constraints univdecl_constraints univdecl_instance =
  let open UState in
  { univdecl_qualities = [];
    univdecl_extensible_instance;
    univdecl_extensible_qualities = false;
    univdecl_extensible_constraints;
    univdecl_constraints;
    univdecl_instance}
let default_univ_decl = UState.default_univ_decl
let dest_udecl ({ UState.univdecl_instance ; univdecl_constraints } : UState.universe_decl) =
  univdecl_instance, univdecl_constraints

let universe_constraint : univ_cst API.Conversion.t =
  (* lt and eq are also the constructors of cmp *)
  let open API.Conversion in let open API.AlgebraicData in declare ~variant:"rocq.1" {
  ty = TyName "univ-constraint";
  doc = "Constraint between two universes level variables";
  pp = (fun fmt _ -> Format.fprintf fmt "<todo>");
  constructors = [
    K("lt","",A(universe_level_variable,A(universe_level_variable,N)),
      B (fun u1 u2 -> (u1,univ_lt,u2)),
      M (fun ~ok ~ko -> function (l1,Univ.Lt,l2) -> ok l1 l2 | _ -> ko ()));
    K("le","",A(universe_level_variable,A(universe_level_variable,N)),
      B (fun u1 u2 -> (u1,univ_le,u2)),
      M (fun ~ok ~ko -> function (l1,Univ.Le,l2) -> ok l1 l2 | _ -> ko ()));
    K("eq","",A(universe_level_variable,A(universe_level_variable,N)),
      B (fun u1 u2 -> (u1,univ_eq,u2)),
      M (fun ~ok ~ko -> function (l1,Univ.Eq,l2) -> ok l1 l2 | _ -> ko ()))
  ]
} |> API.ContextualConversion.(!<)
[%%else]
type univ_cst = Univ.UnivConstraint.t
type univ_csts = Univ.UnivConstraints.t
let univ_lt = Univ.UnivConstraint.Lt
let univ_le = Univ.UnivConstraint.Le
let univ_eq = Univ.UnivConstraint.Eq
let univ_csts_of_list = Univ.UnivConstraints.of_list
let univ_csts_to_list = Univ.UnivConstraints.elements
let evd_merge_ctx_set rigid = Evd.merge_sort_context_set rigid
let subst_univs_constraints x = UVars.subst_univs_constraints x
let univs_of_csts x = PConstraints.univs @@ UVars.UContext.constraints x
let mk_universe_decl univdecl_extensible_instance univdecl_extensible_constraints univdecl_univ_constraints univdecl_instance =
  let open UState in
  { univdecl_qualities = [];
    univdecl_extensible_instance;
    univdecl_elim_constraints = Sorts.ElimConstraints.empty;
    univdecl_extensible_qualities = false;
    univdecl_extensible_constraints;
    univdecl_univ_constraints;
    univdecl_instance}
let default_univ_decl = UState.default_univ_decl
let dest_udecl ({ UState.univdecl_instance ; univdecl_univ_constraints } : UState.universe_decl) =
  univdecl_instance, univdecl_univ_constraints

let universe_constraint : univ_cst API.Conversion.t =
  (* lt and eq are also the constructors of cmp *)
  let open API.Conversion in let open API.AlgebraicData in declare ~variant:"rocq.1" {
  ty = TyName "univ-constraint";
  doc = "Constraint between two universes level variables";
  pp = (fun fmt _ -> Format.fprintf fmt "<todo>");
  constructors = [
    K("lt","",A(universe_level_variable,A(universe_level_variable,N)),
      B (fun u1 u2 -> (u1,univ_lt,u2)),
      M (fun ~ok ~ko -> function (l1,Univ.UnivConstraint.Lt,l2) -> ok l1 l2 | _ -> ko ()));
    K("le","",A(universe_level_variable,A(universe_level_variable,N)),
      B (fun u1 u2 -> (u1,univ_le,u2)),
      M (fun ~ok ~ko -> function (l1,Univ.UnivConstraint.Le,l2) -> ok l1 l2 | _ -> ko ()));
    K("eq","",A(universe_level_variable,A(universe_level_variable,N)),
      B (fun u1 u2 -> (u1,univ_eq,u2)),
      M (fun ~ok ~ko -> function (l1,Univ.UnivConstraint.Eq,l2) -> ok l1 l2 | _ -> ko ()))
  ]
} |> API.ContextualConversion.(!<)
[%%endif]


let universe_variance : (Univ.Level.t * UVars.Variance.t option) API.Conversion.t =
  let open API.Conversion in let open API.AlgebraicData in declare {
  ty = TyName "univ-variance";
  doc = "Variance of a universe level variable";
  pp = (fun fmt _ -> Format.fprintf fmt "<todo>");
  constructors = [
    K("auto","",A(universe_level_variable,N),
      B (fun u -> u,None),
      M (fun ~ok ~ko -> function (u,None) -> ok u | _ -> ko ()));
    K("covariant","",A(universe_level_variable,N),
      B (fun u -> u,Some UVars.Variance.Covariant),
      M (fun ~ok ~ko -> function (u,Some UVars.Variance.Covariant) -> ok u | _ -> ko ()));
    K("invariant","",A(universe_level_variable,N),
      B (fun u -> u,Some UVars.Variance.Invariant),
      M (fun ~ok ~ko -> function (u,Some UVars.Variance.Invariant) -> ok u | _ -> ko ()));
    K("irrelevant","",A(universe_level_variable,N),
      B (fun u -> u,Some UVars.Variance.Invariant),
      M (fun ~ok ~ko -> function (u,Some UVars.Variance.Irrelevant) -> ok u | _ -> ko ()));
  ]
} |> API.ContextualConversion.(!<)

type universe_decl = (Univ.Level.t list * bool) * (univ_csts * bool)
type universe_decl_cumul = ((Univ.Level.t * UVars.Variance.t option) list  * bool) * (univ_csts * bool)

type any_universe_decl =
  | NonCumul of universe_decl
  | Cumul of universe_decl_cumul

let universe_decl : any_universe_decl API.Conversion.t =
  let open API.Conversion in let open API.BuiltInData in let open API.AlgebraicData in let open Elpi.Builtin in declare {
  ty = TyName "upoly-decl";
  doc = "Constraints for a non-cumulative declaration. Boolean tt means loose (e.g. the '+' in f@{u v + | u < v +})";
  pp = (fun fmt _ -> Format.fprintf fmt "<todo>");
  constructors = [
    K("upoly-decl","",A(list universe_level_variable,A(bool,A(list universe_constraint,A(bool,N)))),
     B (fun x sx y sy-> NonCumul ((x,sx),(univ_csts_of_list  y,sy))),
     M (fun ~ok ~ko -> function NonCumul ((x,sx),(y,sy)) -> ok x sx (univ_csts_to_list y) sy | Cumul _ -> ko ()));
    K("upoly-decl-cumul","",A(list universe_variance,A(bool,A(list universe_constraint,A(bool,N)))),
     B (fun x sx y sy -> Cumul ((x,sx),(univ_csts_of_list y,sy))),
     M (fun ~ok ~ko -> function Cumul ((x,sx),(y,sy)) -> ok x sx (univ_csts_to_list y) sy | NonCumul _ -> ko ()))
  ]
} |> API.ContextualConversion.(!<)

(* All in one data structure to represent the Coq context and its link with
   the elpi one:
   - section is not part of the elpi context, but Coq's evars are applied
     also to that part
   - proof is the named_context with proof variables only (no section part)
   - local is the rel_context
   - db2rel stores how many locally bound (rel) variables were there when
     the binder for the given dbl is crossed: see lp2term
   - env is a Coq environment corresponding to section + proof + local *)
type empty = [ `Options ]
type full = [ `Options | `Context ]

(* Readback of UVars into ... *)
type ppoption = All | Most | Normal
type hole_mapping =
  | Verbatim   (* 1:1 correspondence between UVar and Evar *)
  | Heuristic  (* new UVar outside Llam is pruned before being linked to Evar *)
  | Implicit   (* No link, UVar is intepreted as a "hole" constant *)
type uinstanceoption =
  | NoInstance
    (* the elpi command involved has to generate a fresh instance *)
  | ConcreteInstance of UVars.Instance.t
    (* a concrete instance was provided, the command will use it *)
  | VarInstance of (F.Elpi.t * E.term list * inv_rel_key)
    (* a variable was provided, the command will compute the instance to unify with it *)
type universe_decl_option =
  | NotUniversePolymorphic
  | Cumulative of universe_decl_cumul
  | NonCumulative of universe_decl
type options = {
  hoas_holes : hole_mapping option;
  local : bool option;
  user_warns : UserWarn.t option;
  primitive : bool option;
  failsafe : bool; (* readback is resilient to illformed terms *)
  ppwidth : int;
  pp : ppoption;
  pplevel : Constrexpr.entry_relative_level;
  using : string option;
  inline : Declaremods.inline;
  uinstance : uinstanceoption;
  universe_decl : universe_decl_option;
  reversible : bool option;
  keepunivs : bool option;
  redflags : RedFlags.reds option;
  no_tc: bool option;
  algunivs : bool option;
  located : API.Ast.Loc.t option; (* @located! *)
}
let default_options () = {
  hoas_holes = Some Verbatim;
  local = None;
  user_warns = None;
  primitive = None;
  failsafe = false;
  ppwidth = Option.default 80 (Topfmt.get_margin ());
  pp = Normal;
  pplevel = Constrexpr.LevelSome;
  using = None;
  inline = Declaremods.NoInline;
  uinstance = NoInstance;
  universe_decl = NotUniversePolymorphic;
  reversible = None;
  keepunivs = None;
  redflags = None;
  no_tc = None;
  algunivs = None;
  located = None;
}
let make_options ~hoas_holes ~local ~warn ~depr ~primitive ~failsafe ~ppwidth
  ~pp ~pplevel ~using ~inline ~uinstance ~universe_decl ~reversible ~keepunivs
  ~redflags ~no_tc ~algunivs ~located =
  let user_warns = Some UserWarn.{ depr; warn } in
  { hoas_holes; local; user_warns; primitive; failsafe; ppwidth; pp;
    pplevel; using; inline; uinstance; universe_decl; reversible; keepunivs;
    redflags; no_tc; algunivs; located }
let make_warn = UserWarn.make_warn

type 'a conv_context = {
  section : Names.Id.t list;
  section_len : int;
  proof : EConstr.named_context;
  proof_len : int;
  local : (int * EConstr.rel_declaration) list;
  local_len : int;
  env : Environ.env;
  db2name : Names.Id.t Int.Map.t;
  name2db : int Names.Id.Map.t;
  db2rel : int Int.Map.t;
  names : Id.Set.t;
  options : options;
  hyps : E.hyp list;
}
let upcast (x : [> `Options ] conv_context) : full conv_context = (x :> full conv_context)

let pr_coq_ctx { env; db2name; db2rel } sigma =
  let open Pp in
  v 0 (
    str "Mapping from DBL:"++ cut () ++ str "  " ++
    v 0 (prlist_with_sep cut (fun (i,n) -> str(E.Constants.show i) ++ str " |-> " ++ Id.print n)
        (Int.Map.bindings db2name)) ++ cut () ++
    v 0 (prlist_with_sep cut (fun (i,n) -> str(E.Constants.show i) ++ str " |-> " ++ int n)
      (Int.Map.bindings db2rel)) ++ cut () ++
    str "Named:" ++ cut () ++ str "  " ++
    v 0 (Printer.pr_named_context_of env sigma) ++ cut () ++
    str "Rel:" ++ cut () ++ str "  " ++
    v 0 (Printer.pr_rel_context_of env sigma) ++ cut ()
  )

let propc   = E.Constants.declare_global_symbol "prop"
let spropc   = E.Constants.declare_global_symbol "sprop"
let typc   = E.Constants.declare_global_symbol "typ"

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2"]
let ppsort fmt = function
  | Sorts.Type _ -> Format.fprintf fmt "Type"
  | Sorts.Set -> Format.fprintf fmt "Set"
  | Sorts.Prop -> Format.fprintf fmt "Prop"
  | Sorts.SProp -> Format.fprintf fmt "SProp"
  | Sorts.QSort _ -> Format.fprintf fmt "QSort"
[%%else]
let ppsort fmt = function
  | Sorts.Type _ -> Format.fprintf fmt "Type"
  | Sorts.Set -> Format.fprintf fmt "Set"
  | Sorts.Prop -> Format.fprintf fmt "Prop"
  | Sorts.SProp -> Format.fprintf fmt "SProp"
  | Sorts.GSort _ -> Format.fprintf fmt "GSort"
  | Sorts.VSort _ -> Format.fprintf fmt "VSort"
[%%endif]

let sort : (Sorts.t, _ conv_context, API.Data.constraints) API.ContextualConversion.t =
  let open API.ContextualConversion in
  {
  ty = API.Conversion.TyName "sort";
  pp_doc = (fun fmt () ->
    Format.fprintf fmt "%% Sorts (kinds of types)\n";
    Format.fprintf fmt "data sort.\n";
    Format.fprintf fmt "symb prop  : sort.         %% impredicative sort of propositions\n";
    Format.fprintf fmt "symb sprop : sort.         %% impredicative sort of propositions with definitional proof irrelevance\n";
    Format.fprintf fmt "symb typ   : univ -> sort. %% predicative sort of data (carries a universe level)\n";
  );
  pp = ppsort;
  embed = (fun ~depth { options } _ state s ->
    match s with
    | Sorts.Prop -> state, E.mkConst propc, []
    | Sorts.SProp -> state, E.mkConst spropc, []
    | Sorts.Set ->
        let state, u, gls = univ.embed ~depth state Univ.Universe.type0 in
        state, E.mkApp typc u [], gls
    | Sorts.Type u ->
        let state, u, gls = univ.embed ~depth state u in
        state, E.mkApp typc u [], gls
    | _ -> nYI "sort polymorphism");
  readback = (fun ~depth { options } _ state t ->
    match E.look ~depth t with
    | E.Const c when c == propc -> state, Sorts.prop, []
    | E.Const c when c == spropc -> state, Sorts.sprop, []
    | E.App(c,u,[]) when c == typc ->
        let state, u, gls = univ.readback ~depth state u in
        state, Sorts.sort_of_univ u ,gls
    | E.UnifVar(k,_) -> begin
        let m = S.get um state in
        try
          let u = UM.host k m in
          state, Sorts.sort_of_univ u, []
        with Not_found ->
          let state, (_,u) = new_univ_level_variable state in
          let state = S.update um state (UM.add k u) in
          state, Sorts.sort_of_univ u, []
        end
    | _ ->  raise API.Conversion.(TypeErr(TyName"sort",depth,t)));
  constants = [propc; spropc; typc];
}

let ast_sort ~loc = function
  | Sorts.Prop -> A.mkGlobal ~loc propc
  | Sorts.SProp -> A.mkGlobal ~loc spropc
  | Sorts.Set -> A.mkAppGlobal ~loc ~hdloc:loc typc (A.mkOpaque ~loc @@ univino Univ.Universe.type0) []
  | Sorts.Type u -> A.mkAppGlobal ~loc ~hdloc:loc typc (A.mkOpaque ~loc @@ univino u) []
  | _ -> assert false


let unspec2opt = function Elpi.Builtin.Given x -> Some x | Elpi.Builtin.Unspec -> None
let opt2unspec = function Some x -> Elpi.Builtin.Given x | None -> Elpi.Builtin.Unspec

(* constants *)

type global_constant = Variable of Names.Id.t  | Constant of Names.Constant.t
let hash_global_constant = function
  | Variable id -> Names.Id.hash id
  | Constant c -> Names.Constant.CanOrd.hash c
let compare_global_constant x y = match x,y with
  | Variable v1, Variable v2 -> Names.Id.compare v1 v2
  | Constant c1, Constant c2 -> Names.Constant.CanOrd.compare c1 c2
  | Variable _, _ -> -1
  | _ -> 1

let global_constant_of_globref = function
  | GlobRef.VarRef x -> Variable x
  | GlobRef.ConstRef x -> Constant x
  | x -> CErrors.anomaly Pp.(str"not a global constant: " ++ (Printer.pr_global x))

let ({ CD.isc = isconstant; cout = constantout; cin = constantin; cino = constantino },constant),
    ({ CD.isc = isinductive; cout = inductiveout; cin = inductivein; cino = inductiveino },inductive),
    ({ CD.isc = isconstructor; cout = constructorout; cin = constructorin; cino = constructorino },constructor) =
  let open API.RawOpaqueData in
  declare {
    name = "constant";
    doc = "Global constant name";
    pp = (fun fmt x ->
      let x = match x with
        | Variable x -> GlobRef.VarRef x
        | Constant c -> GlobRef.ConstRef c in
      Format.fprintf fmt "«%a»" Pp.pp_with (Printer.pr_global x));
    compare = compare_global_constant;
    hash = hash_global_constant;
    hconsed = false;
    constants = [];
  },
  declare {
    name = "inductive";
    doc = "Inductive type name";
    pp = (fun fmt x -> Format.fprintf fmt "«%a»" Pp.pp_with (Printer.pr_global (GlobRef.IndRef x)));
    compare = Names.Ind.CanOrd.compare;
    hash = Names.Ind.CanOrd.hash;
    hconsed = false;
    constants = [];
  },
  declare {
    name = "constructor";
    doc = "Inductive constructor name";
    pp = (fun fmt x -> Format.fprintf fmt "«%a»" Pp.pp_with (Printer.pr_global (GlobRef.ConstructRef x)));
    compare = Names.Construct.CanOrd.compare;
    hash = Names.Construct.CanOrd.hash;
    hconsed = false;
    constants = [];
  }
;;
let inductiveina ~loc x = A.mkOpaque ~loc (inductiveino x)
let constantina ~loc x = A.mkOpaque ~loc (constantino x)
let constructorina ~loc x = A.mkOpaque ~loc (constructorino x)

let subst_cdata subst c =
  if isconstant c then
    match constantout c with
    | Variable _ -> c
    | Constant k ->
      let k' = Mod_subst.subst_constant subst k in
      if k == k' then c else constantino (Constant k')
  else if isinductive c then
    let i = inductiveout c in
    let i' = Mod_subst.subst_ind subst i in
    if i == i' then c else inductiveino i'
  else if isconstructor c then
    let k = constructorout c in
    let k' = Mod_subst.subst_constructor subst k in
    if k == k' then c else constructorino k'
  else c

let compare_instances x y =
  let qx, ux = UVars.Instance.to_array x
  and qy, uy = UVars.Instance.to_array y in
  Util.Compare.(compare [(CArray.compare Sorts.Quality.compare, qx, qy); (CArray.compare Univ.Level.compare, ux, uy)])

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2"]
let ppinst u = UVars.Instance.pr Sorts.QVar.raw_pr UnivNames.pr_level_with_global_universes u
[%%else]
let ppinst u = UVars.Instance.pr Sorts.raw_printer u
[%%endif]

let uinstancein, uinstanceino, isuinstance, uinstanceout, uinstance =
  let { CD.cin; cino; isc; cout }, uinstance = CD.declare {
    CD.name = "univ-instance";
    doc = "Universes level instance for a universe-polymorphic constant";
    pp = (fun fmt x ->
      let s = Pp.string_of_ppcmds (ppinst x) in
      Format.fprintf fmt "«%s»" s);
    compare = compare_instances;
    hash = UVars.Instance.hash;
    hconsed = false;
    constants = [];
  } in
  cin, cino, isc, cout, uinstance
;;

let uinstanceina ~loc x = A.mkOpaque ~loc (uinstanceino x)

let collect_term_variables ~depth t =
  let rec aux ~depth acc t =
    match E.look ~depth t with
    | E.CData c when isconstant c ->
        begin match constantout c with
        | Variable id -> id :: acc
        | _ -> acc
        end
    | x -> fold_elpi_term aux acc ~depth x
  in
  aux ~depth [] t

let constc = E.Constants.declare_global_symbol "const"
let indcc = E.Constants.declare_global_symbol "indc"
let indtc = E.Constants.declare_global_symbol "indt"

let gref : Names.GlobRef.t API.Conversion.t = {
  API.Conversion.ty = API.Conversion.TyName "gref";
  pp_doc = (fun fmt () ->
    Format.fprintf fmt "%% Global objects: inductive types, inductive constructors, definitions@\n";
    Format.fprintf fmt "data gref.@\n";
    Format.fprintf fmt "symb const : constant    -> gref. %% Nat.add, List.append, ...@\n";
    Format.fprintf fmt "symb indt  : inductive   -> gref. %% nat, list, ...@\n";
    Format.fprintf fmt "symb indc  : constructor -> gref. %% O, S, nil, cons, ...@\n";
    );
  pp = (fun fmt x ->
    Format.fprintf fmt "«%a»" Pp.pp_with (Printer.pr_global x));
  embed = (fun ~depth state -> function
    | GlobRef.IndRef i -> state, E.mkApp indtc (inductivein i) [], []
    | GlobRef.ConstructRef c -> state, E.mkApp indcc (constructorin c) [], []
    | GlobRef.VarRef v -> state, E.mkApp constc (constantin (Variable v)) [], []
    | GlobRef.ConstRef c -> state, E.mkApp constc (constantin (Constant c)) [], []
    );
  readback = (fun ~depth state t ->
    match E.look ~depth t with
    | E.App(c,t,[]) when c == indtc ->
        begin match E.look ~depth t with
        | E.CData d when isinductive d -> state, GlobRef.IndRef (inductiveout d), []
        | _ -> raise API.Conversion.(TypeErr(TyName"inductive",depth,t)); end
    | E.App(c,t,[]) when c == indcc ->
        begin match E.look ~depth t with
        | E.CData d when isconstructor d -> state, GlobRef.ConstructRef (constructorout d), []
        | _ -> raise API.Conversion.(TypeErr(TyName"constructor",depth,t)); end
    | E.App(c,t,[]) when c == constc ->
        begin match E.look ~depth t with
        | E.CData d when isconstant d ->
            begin match constantout d with
            | Variable v -> state, GlobRef.VarRef v, []
            | Constant v -> state, GlobRef.ConstRef v, [] end
        | _ -> raise API.Conversion.(TypeErr(TyName"constant",depth,t)); end
    | _ -> raise API.Conversion.(TypeErr(TyName"gref",depth,t));
  );
  constants = [constc; indtc; indcc];
}

let abbreviation =
  let open API.OpaqueData in
  declare {
    name = "abbreviation";
    doc = "Name of an abbreviation";
    pp = (fun fmt x -> Format.fprintf fmt "«%s»" (KerName.to_string x));
    compare = KerName.compare;
    hash = KerName.hash;
    hconsed = false;
    constants = [];
  }

module GROrd = struct
  include Names.GlobRef.CanOrd
  let show x = Pp.string_of_ppcmds (Printer.pr_global x)
  let pp fmt x = Format.fprintf fmt "%a" Pp.pp_with (Printer.pr_global x)
end
module GRMap = U.Map.Make(GROrd)
module GRSet = U.Set.Make(GROrd)

let globalc  = E.Constants.declare_global_symbol "global"
let pglobalc  = E.Constants.declare_global_symbol "pglobal"

module GrefCache = Hashtbl.Make(GlobRef.UserOrd)
let cache = GrefCache.create 13

let assert_in_coq_gref_consistent ~poly gr =
  match Global.is_polymorphic gr, poly with
  | true, true -> ()
  | false, false -> ()
  | true, false ->
    elpi_type_error Printf.(sprintf "Universe polymorphic gref %s used with the 'global' term constructor" (GROrd.show gr))
  | false, true ->
    elpi_type_error Printf.(sprintf "Non universe polymorphic gref %s used with the 'pglobal' term constructor" (GROrd.show gr))
;;

let assert_in_elpi_gref_consistent ~poly gr =
  match Global.is_polymorphic gr, poly with
  | true, true -> ()
  | false, false -> ()
  | true, false ->
    elpi_anomaly Printf.(sprintf "Universe polymorphic gref %s used with the 'global' term constructor" (GROrd.show gr))
  | false, true ->
    elpi_anomaly Printf.(sprintf "Non universe polymorphic gref %s used with the 'pglobal' term constructor" (GROrd.show gr))
;;


let in_elpi_gr ~depth s r =
  try
    GrefCache.find cache r
  with Not_found ->
    let s, t, gl = gref.API.Conversion.embed ~depth s r in
    assert (gl = []);
    let x = E.mkAppGlobal globalc t [] in
    GrefCache.add cache r x;
    x

let in_elpiast_gref ~loc r =
  match r with
  | GlobRef.IndRef i -> A.mkAppGlobal ~loc ~hdloc:loc indtc (inductiveina ~loc i) []
  | GlobRef.ConstructRef c -> A.mkAppGlobal ~loc ~hdloc:loc indcc (constructorina ~loc c) []
  | GlobRef.VarRef v -> A.mkAppGlobal ~loc ~hdloc:loc constc (constantina ~loc (Variable v)) []
  | GlobRef.ConstRef c -> A.mkAppGlobal ~loc ~hdloc:loc constc (constantina ~loc (Constant c)) []

let in_elpiast_gr ~loc r =
  assert_in_elpi_gref_consistent ~poly:false r;
  A.mkAppGlobal ~loc  ~hdloc:loc globalc (in_elpiast_gref ~loc r) []

let in_elpi_poly_gr ~depth s r i =
  let open API.Conversion in
  let s, t, gl = gref.embed ~depth s r in
  assert (gl = []);
  E.mkApp pglobalc t [i]

let in_elpiast_poly_gr ~loc r i =
  assert_in_elpi_gref_consistent ~poly:true r;
  let t = in_elpiast_gref ~loc r in
  A.mkAppGlobal ~loc ~hdloc:loc pglobalc t [i]

let in_elpi_poly_gr_instance ~depth s r i =
  let open API.Conversion in
  let s, i, gl = uinstance.embed ~depth s i in
  assert (gl = []);
  in_elpi_poly_gr ~depth s r i

let in_elpiast_poly_gr_instance ~loc r i =
  assert_in_elpi_gref_consistent ~poly:true r;
  let i = uinstanceina ~loc i in
  in_elpiast_poly_gr ~loc r i
  
let in_coq_gref ~depth ~origin ~failsafe s t =
  try
    let s, t, gls = gref.API.Conversion.readback ~depth s t in
    assert_in_coq_gref_consistent ~poly:false t;
    assert(gls = []);
    s, t
  with API.Conversion.TypeErr _ ->
    if failsafe then
      s, Rocqlib.lib_ref "elpi.unknown_gref"
    else
      err Pp.(str "The term " ++ str(pp2string (P.term depth) origin) ++
        str " cannot be represented in Coq since its gref part is illformed")

let mpin, ismp, mpout, modpath =
  let { CD.cin; isc; cout }, x = CD.declare {
    CD.name = "modpath";
    doc = "Name of a module /*E*/";
    pp = (fun fmt x ->
            Format.fprintf fmt "«%s»" (Names.ModPath.to_string x));
    compare = Names.ModPath.compare;
    hash = Names.ModPath.hash;
    hconsed = false;
    constants = [];
  } in
  cin, isc, cout, x
;;
let mptyin, istymp, mptyout, modtypath =
  let { CD.cin; isc; cout }, x = CD.declare {
    CD.name = "modtypath";
    doc = "Name of a module type /*E*/";
    pp = (fun fmt x ->
            Format.fprintf fmt "«%s»" (Names.ModPath.to_string x));
    compare = Names.ModPath.compare;
    hash = Names.ModPath.hash;
    hconsed = false;
    constants =[];
  } in
  cin, isc, cout, x
;;

let in_elpi_modpath ~ty mp = if ty then mptyin mp else mpin mp
let is_modpath ~depth t =
  match E.look ~depth t with E.CData x -> ismp x | _ -> false
let is_modtypath ~depth t =
  match E.look ~depth t with E.CData x -> istymp x | _ -> false
let in_coq_modpath ~depth t =
  match E.look ~depth t with
  | E.CData x when ismp x -> mpout x
  | E.CData x when istymp x -> mptyout x
  | _ -> assert false

(* ********************************* }}} ********************************** *)

(* {{{ constants (app, fun, ...) ****************************************** *)
(* binders *)
let lamc   = E.Constants.declare_global_symbol "fun"
let in_elpi_lam n s t = E.mkApp lamc (in_elpi_name n) [s;E.mkLam t]

let in_elpiast_lam ~loc n s t =
  A.mkAppGlobal ~loc ~hdloc:loc lamc (in_elpiast_name ~loc n) [s;A.mkLam ~loc (name_of_name ~loc n) t]

let prodc  = E.Constants.declare_global_symbol "prod"
let in_elpi_prod n s t = E.mkApp prodc (in_elpi_name n) [s;E.mkLam t]
let in_elpiast_prod ~loc n s t =
  A.mkAppGlobal ~loc~hdloc:loc  prodc (in_elpiast_name ~loc n) [s;A.mkLam ~loc (name_of_name ~loc n) t]

let letc   = E.Constants.declare_global_symbol "let"
let in_elpi_let n b s t = E.mkApp letc (in_elpi_name n) [s;b;E.mkLam t]
let in_elpiast_let ~loc n ~ty:s ~bo:b t =
  A.mkAppGlobal ~loc ~hdloc:loc letc (in_elpiast_name ~loc n) [s;b;A.mkLam ~loc (name_of_name ~loc n) t]

(* other *)
let appc   = E.Constants.declare_global_symbol "app"

let in_elpi_app_Arg ~depth hd args = E.mkAppMoreArgs ~depth hd args

let flatten_appc ~depth hd (args : E.term list) =
  if E.isApp ~depth hd then
  match E.look ~depth hd with
  | E.App(c,x,[]) when c == appc ->
      E.mkApp appc (U.list_to_lp_list (U.lp_list_to_list ~depth x @ args)) []
  | _ -> 
    E.mkApp appc (U.list_to_lp_list (hd :: args)) []
  else
    E.mkApp appc (U.list_to_lp_list (hd :: args)) []

let in_elpi_appl ~depth hd (args : E.term list) =
  if args = [] then hd
  else flatten_appc ~depth hd args

let flatten_appc_ast ~loc hd args =
  match hd with
  | { A.it = A.App(g,c,_,x,[]); loc } when API.Ast.Name.is_global c appc ->
      A.mkAppGlobal ~loc ~hdloc:loc appc (A.ne_list_to_lp_list (A.lp_list_to_list x @ args)) []
  | { loc } -> A.mkAppGlobal ~loc ~hdloc:loc appc (A.ne_list_to_lp_list (hd :: args)) []
  
let in_elpiast_appl ~loc hd args =
  if args = [] then hd
  else flatten_appc_ast ~loc hd args

(* located T Loc: only generated by #[arguments(raw(located))], dropped by readback
   unless a term skeleton is read back, see lp2skeleton *)
let locatedc = E.Constants.declare_global_symbol "located"

(* When reading back a term skeleton (located T Loc) becomes the marker
   (elpi.located N T), where N is a key of this map *)
let skeleton_locs : (int * Loc.t Int.Map.t) option S.component =
  S.declare_component ~name:"rocq-elpi:skeleton-locs" ~descriptor:interp_state
    ~pp:(fun _ _ -> ()) ~init:(fun () -> None) ~start:(fun x -> x) ()

let located_marker () =
  EConstr.of_constr (UnivGen.constr_of_monomorphic_global (Global.env ()) (Rocqlib.lib_ref "elpi.located"))

let strip_located_marker sigma t =
  match EC.kind sigma t with
  | C.App(hd,args) when Array.length args = 2 && EC.isRefX (Global.env ()) sigma (Rocqlib.lib_ref "elpi.located") hd -> args.(1)
  | _ -> t
let in_elpiast_located ~loc t l =
  A.mkAppGlobal ~loc ~hdloc:loc locatedc t [A.mkOpaque ~loc (CD.loc.CD.cino l)]


let in_elpi_app ~depth hd (args : E.term array) =
  in_elpi_appl ~depth hd (Array.to_list args)

let matchc = E.Constants.declare_global_symbol "match"

let in_elpi_match (*ci_ind ci_npar ci_cstr_ndecls ci_cstr_nargs*) t rt bs =
  E.mkApp matchc t [rt; U.list_to_lp_list bs]

let in_elpiast_match ~loc t rt bs =
  A.mkAppGlobal ~loc ~hdloc:loc matchc t [rt;A.list_to_lp_list ~loc bs]

let fixc   = E.Constants.declare_global_symbol "fix"

let in_elpi_fix name rno ty bo =
  E.mkApp fixc (in_elpi_name name) [CD.of_int rno; ty; E.mkLam bo]

let in_elpiast_fix ~loc n rno ty bo =
  A.mkAppGlobal ~loc ~hdloc:loc fixc (in_elpiast_name ~loc n) [A.mkOpaque ~loc @@ CD.int.cino rno; ty; A.mkLam ~loc (name_of_name ~loc n) bo]

let mfixc = E.Constants.declare_global_symbol "mfix"
let mfix_tyc   = E.Constants.declare_global_symbol "mfix-ty"
let mfix_boc = E.Constants.declare_global_symbol "mfix-bo"

let in_elpiast_mfix ~loc names_rnos_tys focus_idx bodies =
  (* assert (List.length names_rnos_tys = List.length bodies); *)
  let focus_recno = (List.nth names_rnos_tys focus_idx |> fun (_,x,_) -> x) in
  let inner = A.mkAppGlobal ~loc ~hdloc:loc mfix_boc (A.list_to_lp_list ~loc bodies) [] in
  let block =
    List.fold_right (fun (name, rno, ty) acc ->
      A.mkAppGlobal ~loc ~hdloc:loc mfix_tyc (in_elpiast_name ~loc name)
        [A.mkOpaque ~loc @@ CD.int.cino rno; ty;
         A.mkLam ~loc (name_of_name ~loc name) acc])
      names_rnos_tys inner in
  A.mkAppGlobal ~loc ~hdloc:loc mfixc
    (A.mkOpaque ~loc @@ CD.int.cino focus_idx)
    [A.mkOpaque ~loc @@ CD.int.cino focus_recno;block]

let in_elpi_mfix names_rnos_tys focus_idx bodies =
  (* assert (List.length names_rnos_tys = List.length bodies); *)
  let inner = E.mkApp mfix_boc (U.list_to_lp_list bodies) [] in
  let focus_recno = List.nth names_rnos_tys focus_idx |> fun (_,x,_) -> x in
  let block =
    List.fold_right (fun (name, rno, ty) acc ->
      E.mkApp mfix_tyc (in_elpi_name name) [CD.of_int rno; ty; E.mkLam acc])
    names_rnos_tys inner in
  E.mkApp mfixc (CD.of_int focus_idx) [CD.of_int focus_recno; block]

let cofixc = E.Constants.declare_global_symbol "cofix"

let in_elpi_cofix name ty bo =
  E.mkApp cofixc (in_elpi_name name) [ty; E.mkLam bo]

let in_elpiast_cofix ~loc n ty bo =
  A.mkAppGlobal ~loc ~hdloc:loc cofixc (in_elpiast_name ~loc n) [ty; A.mkLam ~loc (name_of_name ~loc n) bo]

let mcofixc    = E.Constants.declare_global_symbol "mcofix"
let mcofix_tyc = E.Constants.declare_global_symbol "mcofix-ty"
let mcofix_boc = E.Constants.declare_global_symbol "mcofix-bo"

let in_elpiast_mcofix ~loc names_tys focus_idx bodies =
  let inner = A.mkAppGlobal ~loc ~hdloc:loc mcofix_boc (A.list_to_lp_list ~loc bodies) [] in
  let block =
    List.fold_right (fun (name, ty) acc ->
      A.mkAppGlobal ~loc ~hdloc:loc mcofix_tyc (in_elpiast_name ~loc name)
        [ty; A.mkLam ~loc (name_of_name ~loc name) acc])
      names_tys inner in
  A.mkAppGlobal ~loc ~hdloc:loc mcofixc (A.mkOpaque ~loc @@ CD.int.cino focus_idx) [block]

let in_elpi_mcofix names_tys focus_idx bodies =
  let inner = E.mkApp mcofix_boc (U.list_to_lp_list bodies) [] in
  let block =
    List.fold_right (fun (name, ty) acc ->
      E.mkApp mcofix_tyc (in_elpi_name name) [ty; E.mkLam acc])
    names_tys inner in
  E.mkApp mcofixc (CD.of_int focus_idx) [block]

let primitivec   = E.Constants.declare_global_symbol "primitive"


type pstring = Pstring.t
let pp_pstring = Pstring.to_string
let eC_mkString = EC.mkString

type primitive_value =
  | Uint63 of Uint63.t
  | Float64 of Float64.t
  | Pstring of pstring
  | Projection of Projection.t
  | Parray of array_data

let ui63c = E.Constants.declare_global_symbol "uint63"
let fl64c = E.Constants.declare_global_symbol "float64"
let pstrc = E.Constants.declare_global_symbol "pstring"
let projc = E.Constants.declare_global_symbol "proj"
let parrc = E.Constants.declare_global_symbol "array"

let uint63ina ~loc x =     A.mkAppGlobal ~loc ~hdloc:loc primitivec (A.mkAppGlobal ~loc ~hdloc:loc ui63c (A.mkOpaque ~loc (uint63c.cino x)) []) []
let float64ina ~loc x =    A.mkAppGlobal ~loc ~hdloc:loc primitivec (A.mkAppGlobal ~loc ~hdloc:loc fl64c (A.mkOpaque ~loc (float64c.cino x)) []) []
let projectionina ~loc p =
  let n = Names.Projection.(arg p + npars p) in
  A.mkAppGlobal ~loc ~hdloc:loc primitivec (A.mkAppGlobal ~loc ~hdloc:loc projc
    (A.mkOpaque ~loc (projectionc.cino p)) [A.mkOpaque ~loc @@ CD.int.cino n]) []
let pstringina ~loc x =    A.mkAppGlobal ~loc~hdloc:loc  primitivec (A.mkAppGlobal ~loc ~hdloc:loc pstrc (A.mkOpaque ~loc (pstringc.cino x)) []) []
let parrayna ~loc x =    A.mkAppGlobal ~loc~hdloc:loc  primitivec (A.mkAppGlobal ~loc ~hdloc:loc parrc (A.mkOpaque ~loc (parrayc.cino x)) []) []

(* ********************************* }}} ********************************** *)

(* {{{ HOAS : Evd.evar_map -> elpi *************************************** *)

module CoqEngine_HOAS : sig 

  val show_coq_engine : ?with_univs:bool -> coq_engine -> string

  val engine : coq_engine S.component

  val from_env_sigma : Environ.env -> Evd.evar_map -> coq_engine

  (* when the env changes under the hood, we can adapt sigma or drop it but keep
     its constraints *)
  val from_env_keep_univ_of_sigma :  uctx:Univ.ContextSet.t -> env0:Environ.env -> env:Environ.env -> Evd.evar_map -> coq_engine
  val from_env_keep_univ_and_sigma : uctx:Univ.ContextSet.t -> env0:Environ.env -> env:Environ.env -> Evd.evar_map -> coq_engine

end = struct

 let pp_coq_engine ?with_univs fmt { sigma } =
   Format.fprintf fmt "%a" Pp.pp_with (Termops.pr_evar_map ?with_univs None (Global.env()) sigma)

let show_coq_engine ?with_univs e = Format.asprintf "%a" (pp_coq_engine ?with_univs) e

 let from_env_sigma global_env sigma =
   {
     global_env;
     sigma;
   }

 let from_env env = from_env_sigma env (Evd.from_env env)


 let demote uctx sigma0 env =
   UState.demote_global_univs uctx (Evd.ustate sigma0)

 let from_env_keep_univ_and_sigma ~uctx ~env0 ~env sigma0 =
   assert(env0 != env);
   let uctx = demote uctx sigma0 env in
   from_env_sigma env (Evd.set_universe_context sigma0 uctx)

let from_env_keep_univ_of_sigma ~uctx ~env0 ~env sigma0 =
   assert(env0 != env);
   let uctx = demote uctx sigma0 env in
   from_env_sigma env (Evd.from_ctx uctx)
 
 let init () =
   from_env (Global.env ())

 let engine : coq_engine S.component =
   S.declare_component ~name:"rocq-elpi:evmap-constraint-type" ~descriptor:interp_state
     ~pp:pp_coq_engine ~init ~start:(fun _ -> init()) ()

end
let () = pre_engine := Some CoqEngine_HOAS.engine
open CoqEngine_HOAS

(* Bidirectional mapping between Elpi's UVars and Coq's Evars.

   Coq evar E is represented by a constraint
   
      evar X1 ty X2

   and eventually a goal

      goal ctx X1 ty attrs

   and the bidirectional mapping

      E <-> X2 \in UVElabMap
      E <-> X1 \in UVRawMap
*)
module CoqEvarKey = struct
  type t = Evar.t
  let compare = Evar.compare
  let pp fmt t = Format.fprintf fmt "%a" Pp.pp_with (Evar.print t)
  let show t = Format.asprintf "%a" pp t
end
module UVElabMap = F.Map(CoqEvarKey)
module UVRawMap = F.Map(CoqEvarKey)

module UVMap = struct
  let elpi k s =
    UVRawMap.elpi k (S.get UVRawMap.uvmap s),
    UVElabMap.elpi k (S.get UVElabMap.uvmap s)

  let add k raw elab s =
    let s = S.update UVRawMap.uvmap s (UVRawMap.add raw k) in
    let s = S.update UVElabMap.uvmap s (UVElabMap.add elab k) in
    s

  (* should we remove this "unsafe" API? *)
  let host elab s =
    try
      UVElabMap.host elab (S.get UVElabMap.uvmap s)
    with Not_found ->
      UVRawMap.host elab (S.get UVRawMap.uvmap s)
      
  let mem_elpi x s =
    try
      let _ = UVElabMap.host x (S.get UVElabMap.uvmap s) in true
    with Not_found -> try
      let _ = UVRawMap.host x (S.get UVRawMap.uvmap s) in true
    with Not_found ->
      false
  [@@ocaml.warning "-32"]

  let mem_host x s =
    try
      let _ = UVElabMap.elpi x (S.get UVElabMap.uvmap s) in true
    with Not_found -> try
      let _ = UVRawMap.elpi x (S.get UVRawMap.uvmap s) in true
    with Not_found ->
      false
    
  let show s =
    "RAW:\n" ^ UVRawMap.show (S.get UVRawMap.uvmap s) ^
    "ELAB:\n" ^ UVElabMap.show (S.get UVElabMap.uvmap s)

  let empty s =
    let s = S.set UVRawMap.uvmap s UVRawMap.empty in
    let s = S.set UVElabMap.uvmap s UVElabMap.empty in
    s
  
  let fold f s acc =
    UVElabMap.fold (fun ev uv sol acc ->
      let ruv = UVRawMap.elpi ev (S.get UVRawMap.uvmap s) in
      f ev ruv uv sol acc)
    (S.get UVElabMap.uvmap s) acc
  
  exception Return of Evar.t

  let rec morally_same_uvar ~depth uv bo =
    match E.look ~depth bo with
    | E.Lam x -> morally_same_uvar ~depth:(depth+1) uv x
    | E.UnifVar(ev,_) -> F.Elpi.equal ev uv
    | _ -> false

  let host_upto_assignment f s =
    try
      UVElabMap.fold (fun ev _ sol _ ->
        match sol with
        | None -> () (* the fast lookup can only fail if the uvar was instantiated (as is expanded or pruned)*)
        | Some sol ->
            if f ev sol then raise (Return ev) else ())
      (S.get UVElabMap.uvmap s) ();
      raise Not_found
    with Return a -> a

  let host_failsafe elab s =
    try
      UVElabMap.host elab (S.get UVElabMap.uvmap s)
    with Not_found ->
    try
      UVRawMap.host elab (S.get UVRawMap.uvmap s)
    with Not_found ->
      host_upto_assignment (fun evar bo -> morally_same_uvar ~depth:0 elab bo) s

  let remove_host evar s =
    let s = S.update UVRawMap.uvmap s (UVRawMap.remove_host evar) in
    let s = S.update UVElabMap.uvmap s (UVElabMap.remove_host evar) in
    s

  let filter_host f s =
    let s = S.update UVRawMap.uvmap s (UVRawMap.filter (fun evar _ -> f evar)) in
    let s = S.update UVElabMap.uvmap s (UVElabMap.filter (fun evar _ -> f evar)) in
    s

end

let fresh_relevance_variable state =
  S.update_return engine state (fun e -> 
    let sigma, qv = Evd.new_quality_variable e.sigma in
    let rv = Sorts.RelevanceVar qv in
    let rv = EConstr.ERelevance.make rv in
    { e with sigma }, rv)

let mk_coq_name state id =
  let state, rv = fresh_relevance_variable state in
  state, Context.make_annot (Name.Name id) rv

let mk_coq_annot state id =
  let state, rv = fresh_relevance_variable state in
  state, Context.make_annot id rv

let in_coq_name ~depth state t =
  match E.look ~depth t with
  | E.CData n when isname n ->
      let name = nameout n in
      let { sigma } = S.get engine state in
       let name = Context.map_annot_relevance (fun x -> EConstr.ERelevance.(make (kind sigma x))) name in
      state, name,[]
  | E.CData n when CD.is_string n ->
     let state, rv = fresh_relevance_variable state in
     let s = CD.to_string n in
     if s = "_" then
      state, Context.make_annot Name.Anonymous rv,[]
     else
      state, Context.make_annot (Name.Name (Id.of_string s)) rv,[]
  | E.UnifVar (ev,args) ->
     let state, rv = fresh_relevance_variable state in
     let annot = Context.make_annot Name.Anonymous rv in
     let state, prune_ev = prune_uvar state ev args in
     state, annot,[prune_ev;API.Conversion.Unify(t,in_elpi_name annot)]
  | _ -> err Pp.(str"Not a name: " ++ str (API.RawPp.Debug.show_term t))

let in_coq_fresh ~id_only =
  let mk_fresh dbl =
    Id.of_string_soft
      (Printf.sprintf "elpi_ctx_entry_%d_" dbl) in
fun ~depth dbl name ~names state ->
  let state, binder, gls = in_coq_name ~depth state name in
  let binder = match binder.Context.binder_name with
        | Name.Anonymous when id_only -> { binder with Context.binder_name = Name.Name (mk_fresh dbl) }
        | Name.Anonymous -> binder
        | Name.Name id when Id.Set.mem id names -> { binder with Context.binder_name = Name.Name (mk_fresh dbl) }
        | Name.Name _ -> binder in
  state, binder, gls

let in_coq_annot ~depth state t = in_coq_name ~depth state t

let in_coq_fresh_annot_name ~depth ~coq_ctx dbl state t =
  in_coq_fresh ~id_only:false ~depth ~names:coq_ctx.names dbl state t

let in_coq_fresh_annot_id ~depth ~names dbl state t =
  let get_name (st,n,gl) = st, Context.map_annot (function Name.Name x -> x | Name.Anonymous -> assert false) n, gl in
  in_coq_fresh ~id_only:true ~depth ~names dbl t state |> get_name


(* Section variables which are not available in the goals at hand, because
   they were cleared. They are not part of the (implicit)
   section part of the context of elpi goals and evars. *)
let hidden_section_vars = S.declare_component ~name:"rocq-elpi:hidden-section-variables" ~descriptor:interp_state
  ~pp:(fun fmt s -> Format.fprintf fmt "%a" Pp.pp_with (Pp.prlist_with_sep Pp.spc Id.print (Id.Set.elements s)))
  ~init:(fun () -> Id.Set.empty) ~start:(fun _ -> Id.Set.empty) ()

(* The global environment, deprived of the hidden section variables *)
let get_section_env state =
  let env = (S.get engine state).global_env in
  let hidden = S.get hidden_section_vars state in
  if Id.Set.is_empty hidden then env
  else
    let named_ctx = Environ.named_context env in
    if List.exists (fun d -> Id.Set.mem (Context.Named.Declaration.get_id d) hidden) named_ctx
    then remove_named_set hidden env
    else env

let section_ids env =
    let named_ctx = Environ.named_context env in
    Context.Named.fold_inside
      (fun acc x -> Context.Named.Declaration.get_id x :: acc)
      ~init:[] named_ctx

let sortc  = E.Constants.declare_global_symbol "sort"

let force_level_of_universe state u =
  match Univ.Universe.level u with
  | Some lvl -> state, lvl, u, Sorts.sort_of_univ u
  | None ->
      let state, (l,v) = new_univ_level_variable state in
      let w = Sorts.sort_of_univ v in
      add_universe_constraint state (constraint_eq (Sorts.sort_of_univ u) w), l, v, w

[%%if coq = "9.0"]
let univ_of_sort = let open Sorts in function
  | SProp | Prop | Set -> Univ.Universe.type0
  | Type u | QSort (_, u) -> u
[%%else]
let univ_of_sort = Sorts.univ_of_sort
[%%endif]

let purge_algebraic_univs_sort state s =
  let sigma = (S.get engine state).sigma in
  match EConstr.ESorts.kind sigma s with
  | Set | Prop | SProp as x -> state, x
  | s ->
      let state, _, _, s = force_level_of_universe state (univ_of_sort s) in
      state, s

let in_elpi_flex_sort t = E.mkApp sortc (E.mkApp typc t []) []
let in_elpiast_flex_sort ~loc t =
  A.mkAppGlobal ~loc ~hdloc:loc sortc (A.mkAppGlobal ~loc ~hdloc:loc typc t []) []

let sort = { sort with API.ContextualConversion.embed = (fun ~depth ctx csts state s ->
  let state, s =
    if ctx.options.algunivs = None || ctx.options.algunivs = Some false then
      purge_algebraic_univs_sort state (EConstr.ESorts.make s)
    else
      state, s in
  sort.API.ContextualConversion.embed ~depth ctx csts state s) }

let in_elpi_sort ~depth ctx csts state s =
  let state, s, gl = sort.API.ContextualConversion.embed ~depth ctx csts state s in
  assert(gl=[]);
  state, E.mkApp sortc s [], gl

let in_elpiast_sort ~loc state s =
  A.mkAppGlobal ~loc ~hdloc:loc sortc (ast_sort ~loc s) []
 

(* ********************************* }}} ********************************** *)

(* {{{ HOAS : EConstr.t -> elpi ******************************************* *)

let get_sigma s = (S.get engine s).sigma
let update_sigma s f = (S.update engine s (fun e -> { e with sigma = f e.sigma }))
let fresh_global_instance_in_state ~rigid s gr =
  let e = S.get engine s in
  let sigma, c = fresh_global_instance ~rigid e.global_env e.sigma gr in
  S.set engine s { e with sigma }, c
let get_global_env s = (S.get engine s).global_env

let norm_array s (x,y,z) =
  let sigma = get_sigma s in
  Array.map (Evarutil.nf_evar sigma) x, Evarutil.nf_evar sigma y, z

let primitive_value : primitive_value API.Conversion.t =
  let module B = Rocq_elpi_utils in
  let open API.AlgebraicData in  declare {
  ty = API.Conversion.TyName "primitive-value";
  doc = "Primitive values";
  pp = (fun fmt -> function
    | Uint63 i -> Format.fprintf fmt "%s" (Uint63.to_string i)
    | Float64 f -> Format.fprintf fmt "%s" (Float64.to_string f)
    | Pstring s -> Format.fprintf fmt "%s" (pp_pstring s)
    | Projection p -> Format.fprintf fmt "%s" (Projection.to_string p)
    | Parray (data,_,_) -> Format.fprintf fmt "<array:%d>" (Array.length data)
    );
  constructors = [
    K("uint63","unsigned integers over 63 bits",A(B.uint63,N),
      B (fun x -> Uint63 x),
      M (fun ~ok ~ko -> function Uint63 x -> ok x | _ -> ko ()));
    K("float64","double precision foalting points",A(B.float64,N),
      B (fun x -> Float64 x),
      M (fun ~ok ~ko -> function Float64 x -> ok x | _ -> ko ()));
    K("pstring","primitive string",A(B.pstring,N),
      B (fun x -> Pstring x),
      M (fun ~ok ~ko -> function Pstring x -> ok x | _ -> ko ()));
    K("proj","primitive projection",A(B.projection,A(API.BuiltInData.int,N)),
      B (fun p n -> Projection p),
      M (fun ~ok ~ko -> function Projection p -> ok p Names.Projection.(arg p + npars p) | _ -> ko ()));
    K("array","primitive array",A(B.parray,N),
      BS (fun p s -> s, Parray (norm_array s p)),
      M (fun ~ok ~ko -> function Parray p -> ok p | _ -> ko ()));
  ]
} |> API.ContextualConversion.(!<)
  
let in_elpi_primitive ~depth state i =
  let state, i, _ = primitive_value.API.Conversion.embed ~depth state i in
  state, E.mkApp primitivec i []

let in_elpiast_primitive ~loc = function
  | Uint63 i -> uint63ina ~loc i
  | Float64 f -> float64ina ~loc f
  | Pstring s -> pstringina ~loc s
  | Projection p -> projectionina ~loc p
  | Parray p -> parrayna ~loc p

let canonical_array_instance = UVars.Instance.of_array ([||], [|Univ.Level.set|])
let canonical_array_einstance = EC.EInstance.make canonical_array_instance

let rec is_primitive_shaped sigma t = match EC.kind sigma t with
  | C.Int _ | C.Float _ | C.String _ -> true
  | C.Array (_, data, dflt, _ty) ->
      Array.for_all (is_primitive_shaped sigma) data && is_primitive_shaped sigma dflt
  | _ -> false

let is_valid_primitive_value sigma t =
  EC.Vars.closed0 sigma t && Evarutil.is_ground_term sigma t && is_primitive_shaped sigma t

[%%if coq = "9.0"]
let get_retroknowledge env = env.Environ.retroknowledge
[%%else]
let get_retroknowledge env = Environ.retroknowledge env
[%%endif]

let describes_primitive_ty env sigma ty : Rocq_elpi_utils.array_element_ty option =
  let retro = get_retroknowledge env in
  let is_retro_const oc t = match oc, EC.kind sigma t with
    | Some c, C.Const (c',_) -> Names.Constant.CanOrd.equal c c'
    | _ -> false
  in
  let rec aux ty =
    if is_retro_const retro.Retroknowledge.retro_int63 ty then Some Rocq_elpi_utils.Int
    else if is_retro_const retro.Retroknowledge.retro_float64 ty then Some Rocq_elpi_utils.Float
    else if is_retro_const retro.Retroknowledge.retro_string ty then Some Rocq_elpi_utils.Pstring
    else match EC.kind sigma ty with
      | C.App (h, [|elem_ty|]) when is_retro_const retro.Retroknowledge.retro_array h ->
          (match aux elem_ty with Some t -> Some (Rocq_elpi_utils.Array t) | None -> None)
      | _ -> None
  in aux ty

let parse_primitive_ty env sigma ty =
  if EC.Vars.closed0 sigma ty && Evarutil.is_ground_term sigma ty
  then describes_primitive_ty env sigma ty else None

let rec classify_primitive_value sigma v : Rocq_elpi_utils.array_element_ty = match EC.kind sigma v with
  | C.Int _ -> Int
  | C.Float _ -> Float
  | C.String _ -> Pstring
  | C.Array (_,_,dflt,_) -> Array (classify_primitive_value sigma dflt)
  | _ -> assert false (* caller must check is_valid_primitive_value first *)

let rec econstr_of_array_element_ty env : Rocq_elpi_utils.array_element_ty -> EC.t = function
  | Int -> EC.of_constr (Typeops.type_of_int env)
  | Float -> EC.of_constr (Typeops.type_of_float env)
  | Pstring -> EC.of_constr (Typeops.type_of_string env)
  | Array t -> EC.mkApp (EC.of_constr (Typeops.type_of_array env canonical_array_instance), [| econstr_of_array_element_ty env t |])

let in_elpi_primitive_value ~depth ~env ~sigma state = function
| C.Int i ->    in_elpi_primitive ~depth state (Uint63 i)
| C.Float f ->  in_elpi_primitive ~depth state (Float64 f)
| C.String s -> in_elpi_primitive ~depth state (Pstring s)
| C.Array(ui,data,dflt,ty) ->
    if fst (UVars.Instance.length (EC.EInstance.kind sigma ui)) <> 0 then
      err Pp.(str "primitive array: unexpected quality-polymorphic instance")
    else (match parse_primitive_ty env sigma ty with
    | None -> err Pp.(str "primitive array: element type is not one of the supported primitive types (uint63/float64/pstring, or an array thereof)")
    | Some elem_ty ->
      if not (Array.for_all (is_valid_primitive_value sigma) data && is_valid_primitive_value sigma dflt) then
        err Pp.(str "primitive array: an element or the default value is not a ground, closed, primitive value")
      else
        in_elpi_primitive ~depth state (Parray(data,dflt,elem_ty)))
| (C.Fix _ | C.CoFix _ | C.Lambda _ | C.App _ | C.Prod _ | C.Case _ | C.Cast _ | C.Construct _ | C.LetIn _ | C.Ind _ | C.Meta _ | C.Rel _ | C.Var _ | C.Proj _ | C.Evar _ | C.Sort _ | C.Const _) -> assert false


let declare_evc = E.Constants.declare_global_symbol "declare-evar"
let rm_evarc = E.Constants.declare_global_symbol "rm-evar"

(* We extend extra_goal with two /delayed/ actions: declaring a new evear to
   elpi and removing a previously declared one. When the actions happen in
   the same FFI call, we cancel them out, see set_extra_goals_postprocessing *)
type API.Conversion.extra_goal +=
  | DeclareEvar of Evar.t * int * F.Elpi.t * F.Elpi.t
  | RmEvar of Evar.t * E.term * E.term

let rec cancel_opposites acc removals = function
  | [] -> []
  | DeclareEvar(e,_,_,_) :: rest when Evar.Set.mem e removals ->
      debug Pp.(fun () -> str "cancelling extra_goal for " ++ Evar.print e);
      cancel_opposites (Evar.Set.add e acc) removals rest
  | RmEvar(e,_,_) :: rest when Evar.Set.mem e acc -> cancel_opposites acc removals rest
  | x :: rest -> x :: cancel_opposites acc removals rest

let rec removals_of acc = function
  | [] -> acc
  | RmEvar(e,_,_) :: rest -> removals_of (Evar.Set.add e acc) rest
  | _ :: rest -> removals_of acc rest

let pp_coq_ctx { env } state =
  try
    Printer.pr_named_context_of env (get_sigma state)
  with e when CErrors.noncritical e ->
    Pp.(str "error in printing: " ++ str (Printexc.to_string e))

let module_inline_core = let open API.AlgebraicData in let open Declaremods in declare {
  ty = API.Conversion.TyName "coq.inline";
  doc = "Coq Module inline directive";
  pp = (fun fmt -> function
    | NoInline -> Format.fprintf fmt "NoInline"
    | DefaultInline -> Format.fprintf fmt "DefaultInline"
    | InlineAt x -> Format.fprintf fmt "InlineAt %d" x);
  constructors = [
    K("coq.inline.no", "Coq's [no inline] (aka !)",N,
      B NoInline,
      M (fun ~ok ~ko -> function NoInline -> ok | _ -> ko ()));
    K("coq.inline.default","The default, can be omitted",N,
      B DefaultInline,
      M (fun ~ok ~ko -> function DefaultInline -> ok | _ -> ko ()));
    K("coq.inline.at","Coq's [inline at <num>]",A(API.BuiltInData.int,N),
      B (fun x -> InlineAt x),
      M (fun ~ok ~ko -> function InlineAt x -> ok x | _ -> ko ()));
  ]
} |> API.ContextualConversion.(!<)
let module_inline_unspec = Elpi.Builtin.unspec module_inline_core
let module_inline_default = { module_inline_unspec with
  API.Conversion.pp = (fun fmt x ->
    module_inline_unspec.API.Conversion.pp fmt (Elpi.Builtin.Given x));
  API.Conversion.embed = (fun ~depth state x ->
    module_inline_unspec.API.Conversion.embed ~depth state (Elpi.Builtin.Given x));
  API.Conversion.readback = (fun ~depth state x ->
     match module_inline_unspec.API.Conversion.readback ~depth state x with
     | state, Elpi.Builtin.Given x, gls -> state,x,gls
     | state, Elpi.Builtin.Unspec, gls -> state,Declaremods.DefaultInline,gls)
}

(* beta, delta and zeta are also constructors of coq.redflag *)
let reduction_flags = let open API.OpaqueData in let open RedFlags in declare ~variant:"rocq.1" {
  name = "coq.redflags";
  doc = "Set of flags for lazy, cbv, ... reductions";
  pp = (fun fmt (x : RedFlags.reds) -> Format.fprintf fmt "TODO");
  compare = Stdlib.compare;
  hash = Hashtbl.hash;
  hconsed = false;
  constants = [
    "coq.redflags.all",           all          ;
    "coq.redflags.allnolet",      allnolet     ;
    "coq.redflags.beta",          beta         ;
    "coq.redflags.betadeltazeta", betadeltazeta;
    "coq.redflags.betaiota",      betaiota     ;
    "coq.redflags.betaiotazeta",  betaiotazeta ;
    "coq.redflags.betazeta",      betazeta     ;
    "coq.redflags.delta",         delta        ;
    "coq.redflags.zeta",          zeta         ;
    "coq.redflags.nored",         nored        ;
];
}

let get_optionc   = E.Constants.declare_global_symbol "get-option"

let get_options ~depth hyps state =
  let is_string ~depth t =
    match E.look ~depth t with
    | E.CData d -> CD.is_string d
    | _ -> false in
  let get_string ~depth t =
    match E.look ~depth t with
    | E.CData d -> CD.to_string d
    | _ -> assert false in
  let options =
    hyps |> CList.map_filter (fun { E.hdepth = depth; E.hsrc = t } ->
    match E.look ~depth t with
    | E.App(c,name,[p]) when c == get_optionc && is_string ~depth name ->
        Some (get_string ~depth name, (p,depth))
    | _ -> None) in
  let map = List.fold_right (fun (k,v) m -> API.Data.StrMap.add k v m) options API.Data.StrMap.empty in
  let get_bool_option name =
    try
      let t, depth = API.Data.StrMap.find name map in
      let _, b, _ = Elpi.Builtin.bool.API.Conversion.readback ~depth state t in
      Some b
    with Not_found -> None in
  let get_string_option name =
    try
      let t, depth = API.Data.StrMap.find name map in
      let _, b, _ = API.BuiltInData.string.API.Conversion.readback ~depth state t in
      Some b
    with Not_found -> None in
  let get_int_option name =
    try
      let t, depth = API.Data.StrMap.find name map in
      let _, b, _ = API.BuiltInData.int.API.Conversion.readback ~depth state t in
      Some b
    with Not_found -> None in
  let locality s =
    if s = Some "default" then None
    else if s = Some "local" then Some true
    else if s = Some "global" then Some false
    else if s = None then None
    else err Pp.(str"Unknown locality attribute: " ++ str (Option.get s)) in
  let pp s =
    if s = Some "all" then All
    else if s = Some "most" then Most
    else Normal in
  let ppwidth = function Some i -> i | None -> 80 in
  let pplevel = function None -> Constrexpr.LevelSome | Some i -> Constrexpr.LevelLe i in
  let get_module_inline_option name =
    try
      let t, depth = API.Data.StrMap.find name map in
      let _, b, _ = module_inline_core.API.Conversion.readback ~depth state t in
      b
    with Not_found -> Declaremods.NoInline in
  let get_pair_option fst snd name =
    try
      let t, depth = API.Data.StrMap.find name map in
      let _, b, _ = Elpi.Builtin.(pair (unspec fst) (unspec snd)).API.Conversion.readback ~depth state t in
      Some b
    with Not_found -> None in
  let get_located_option name =
    match API.Data.StrMap.find_opt name map with
    | None -> None
    | Some (t, depth) ->
      let _, l, _ = Elpi.Builtin.(option API.BuiltInData.loc).API.Conversion.readback ~depth state t in
      l in
  let get_uinstance_option name =
    match API.Data.StrMap.find_opt name map with
    | Some (t, depth) when t <> E.mkDiscard -> begin
      match E.look ~depth t with
      | E.UnifVar (head, args) -> VarInstance (head, args, depth)
      | _ ->
        let _, i, gl = uinstance.Elpi.API.Conversion.readback ~depth state t in
        assert (gl = []);
        ConcreteInstance i
    end
    | _ -> NoInstance in
  let empty2none = function Some "" -> None | x -> x in
  let deprecation = function
    | None -> None
    | Some(since,note) ->
        let since = unspec2opt since |> empty2none in
        let note = unspec2opt note |> empty2none in
        Some { Deprecation.since; note } in
  let warn = function
    | None -> []
    | Some(cats,note) ->
        let cats = unspec2opt cats |> empty2none in
        let note = unspec2opt note |> empty2none in
        Option.cata (fun note -> [make_warn ~note ?cats ()]) [] note in      
  let get_universe_decl () =
    match API.Data.StrMap.find_opt "coq:udecl-cumul" map, API.Data.StrMap.find_opt "coq:udecl" map with
    | None, None -> NotUniversePolymorphic
    | Some _, Some _ -> err Pp.(str"Conflicting attributes: @udecl! and @udecl-cumul! (or @univpoly! and @univpoly-cumul!)")
    | Some (t,depth), None ->
        let _, ud, gl = universe_decl.Elpi.API.Conversion.readback ~depth state t in
        assert (gl = []);
        begin match ud with
        | Cumul ud -> Cumulative ud
        | NonCumul _ -> elpi_type_error "@udecl-cumul! containing a non-cumulative declaration"
        end
    | None, Some (t,depth) ->
      let _, ud, gl = universe_decl.Elpi.API.Conversion.readback ~depth state t in
      assert (gl = []);
      begin match ud with
      | NonCumul ud -> NonCumulative ud
      | Cumul _ -> elpi_type_error "@udecl! containing a cumulative declaration"
      end
    in
  let get_redflags_option () =
    match API.Data.StrMap.find_opt "coq:redflags" map with
    | None -> None
    | Some (t,depth) ->
      let _, rd, gl = reduction_flags.Elpi.API.Conversion.readback ~depth state t in
      assert (gl = []);
      Some rd in
    let depr = deprecation @@ get_pair_option API.BuiltInData.string API.BuiltInData.string "coq:deprecation" in
    let warn = warn @@ get_pair_option API.BuiltInData.string API.BuiltInData.string "coq:warn" in
    let hoas_holes =
      begin match get_bool_option "HOAS:holes" with
      | None -> None
      | Some true -> Some Heuristic
      | Some false -> Some Verbatim end in
    let local = locality @@ get_string_option "coq:locality" in
    let primitive = get_bool_option "coq:primitive" in
    let failsafe = false in
    let ppwidth = ppwidth @@ get_int_option "coq:ppwidth" in
    let pp = pp @@ get_string_option "coq:pp" in
    let pplevel = pplevel @@ get_int_option "coq:pplevel" in
    let using = get_string_option "coq:using" in
    let inline = get_module_inline_option "coq:inline" in
    let uinstance = get_uinstance_option "coq:uinstance" in
    let universe_decl = get_universe_decl () in
    let reversible = get_bool_option "coq:reversible" in
    let no_tc = get_bool_option "coq:no_tc" in
    let keepunivs = get_bool_option "coq:keepunivs" in
    let redflags = get_redflags_option () in
    let algunivs = get_bool_option "coq:keepalgunivs" in
    let located = get_located_option "coq:located" in
    make_options ~hoas_holes ~local ~warn ~depr ~primitive ~failsafe ~ppwidth
      ~pp ~pplevel ~using ~inline ~uinstance ~universe_decl ~reversible ~keepunivs
      ~redflags ~no_tc ~algunivs ~located
let empty_conv_context ~options state =
  let env = get_section_env state in
  let section = section_ids env in
  {
    section;
    section_len = List.length section;
    proof = [];
    proof_len = 0;
    local = [];
    local_len = 0;
    db2name = Int.Map.empty;
    name2db = Names.Id.Map.empty;
    db2rel = Int.Map.empty;
    names = Environ.named_context env |> Context.Named.to_vars;
    env;
    options;
    hyps = [];
  }

let push_coq_ctx_proof i (e,h) coq_ctx =
  assert(coq_ctx.local = []);
  let id = Context.Named.Declaration.get_id e in
 {
  coq_ctx with
  proof = e :: coq_ctx.proof;
  proof_len = 1 + coq_ctx.proof_len;
  env = push_named (EConstr.Unsafe.to_named_decl e) coq_ctx.env;
  db2name = Int.Map.add i id coq_ctx.db2name;
  name2db = Names.Id.Map.add id i coq_ctx.name2db;
  names = Id.Set.add id coq_ctx.names;
  hyps = h :: coq_ctx.hyps;
}

let push_coq_ctx_local i e coq_ctx =
 let rel = 1 + coq_ctx.local_len in
 {
  coq_ctx with
  local = (i,e) :: coq_ctx.local;
  local_len = rel;
  db2rel = Int.Map.add i rel coq_ctx.db2rel;
  env = EConstr.push_rel e coq_ctx.env;
}

(* Not sure this is sufficient, eg we don't restrict evars, but elpi shuld... *)
let restrict_conv_context live_db state { proof; proof_len; local; name2db; env; options; hyps } =
  let named_ctx =
    empty_conv_context ~options state |> List.fold_right2 (fun e h ctx ->
      let id = Context.Named.Declaration.get_id e in
      let db = Names.Id.Map.find id name2db in
      if List.mem db live_db
      then
        push_coq_ctx_proof db (e,h) ctx
      else ctx) proof hyps in

  debug Pp.(fun () ->
      str "restrict_conv_context: named: " ++
      Printer.pr_named_context_of named_ctx.env (get_sigma state));

  let subst_rel_decl env k s = function
    | Context.Rel.Declaration.LocalAssum(n,t) ->

      debug Pp.(fun () ->
          Printer.pr_econstr_env env (get_sigma state) t
          ++str "--"++ int k ++ str"->" ++
          Printer.pr_econstr_env env (get_sigma state) (EConstr.Vars.substnl s k t));

       Context.Rel.Declaration.LocalAssum(n,EConstr.Vars.substnl s k t)
    | Context.Rel.Declaration.LocalDef(n,t,b) ->
       Context.Rel.Declaration.LocalDef(n,EConstr.Vars.substnl s k t,EConstr.Vars.substnl s k b) in

  (named_ctx,[]) |> List.fold_right (fun (db,e) (ctx,s) ->

      debug Pp.(fun () ->
          str"restrict_conv_context: cur rel ctx: " ++
          Printer.pr_rel_context_of ctx.env (get_sigma state) ++ fnl() ++
          str"restrict_conv_context: cur subst: " ++
          prlist_with_sep spc (Printer.pr_econstr_env ctx.env (get_sigma state)) s ++ fnl() ++
          str"restrict_conv_context: looking at " ++
          Names.Name.print (Context.Rel.Declaration.get_name e)
          ++ str"(dbl " ++ int db ++ str")");

    if List.mem db live_db
    then push_coq_ctx_local db (subst_rel_decl ctx.env 0 s e) ctx, (EConstr.mkRel 1) :: List.map (EConstr.Vars.lift 1) s
    else ctx, EConstr.mkProp :: s) local |>
  fun (x,_) -> x

let proof_context_of_evar_info ~global_env ~filtered_hyps =
  snd (split_section_named_context ~global_env filtered_hyps)

let section_ids_of_evar ~env sigma k =
  let EvarInfo info = Evd.find sigma k in
  section_ids_of_named_context ~global_env:env (Evd.evar_filtered_hyps info)

let ctx_env_of_evar_info ~env ~sigma evi =
  let info = Evarutil.nf_evar_info sigma evi in
  let filtered_hyps = Evd.evar_filtered_hyps info in
  let evar_env = Environ.reset_with_named_context filtered_hyps env in
  let ctx = proof_context_of_evar_info ~global_env:env ~filtered_hyps in
  ctx, evar_env

let info_of_undefined_evar ~env ~sigma k =
  let evi = Evd.find_undefined sigma k in
  let ctx, evar_env = ctx_env_of_evar_info ~env ~sigma evi in
  let ty = Evd.evar_concl evi in
  ty, ctx, evar_env

let info_of_defined_evar ~env ~sigma k =
  let evi = Evd.find_defined sigma k in
  assert(Option.has_some evi);
  let evi = Option.get evi in
  let ctx, evar_env = ctx_env_of_evar_info ~env ~sigma evi in
  let Evd.Evar_defined bo = Evd.evar_body evi in
  let ty = Retyping.get_type_of evar_env sigma bo in
  bo, ty, ctx, evar_env


(* ******************************************* *)
(*  <---- depth ---->                          *)
(*  proof_ctx |- pis \ t                       *)
(* ******************************************* *)

let declc = E.Constants.declare_global_symbol "decl"
let defc = E.Constants.declare_global_symbol "def"
let evarc = E.Constants.declare_global_symbol "evar"

let mk_pi rest =
  E.mkBuiltin E.Pi [E.mkLam rest]

let mk_pi_arrow hyp rest =
  mk_pi (E.mkBuiltin E.Impl [hyp;rest])

let mk_decl ~depth name ~ty =
  E.mkApp declc E.(mkConst depth) [in_elpi_name name; ty]

let in_elpiast_decl ~loc ~v name ~ty =
  A.mkAppGlobal ~loc ~hdloc:loc declc v [in_elpiast_name ~loc name;ty]

let mk_def ~depth name ~bo ~ty =
  E.mkApp defc E.(mkConst depth) [in_elpi_name name; ty; bo]

let in_elpiast_def ~loc ~v name ~ty ~bo =
  A.mkAppGlobal ~loc ~hdloc:loc defc v [in_elpiast_name ~loc name;ty;bo]
  
let rec constr2lp coq_ctx ~calldepth ~depth state t =
  assert(depth >= coq_ctx.proof_len);
  let { sigma } = S.get engine state in
  let gls = ref [] in
  let rec aux ~depth env state t = match EC.kind sigma t with
    | C.Rel n -> state, E.mkConst (depth - n)
    | C.Var n ->
         begin
          try state, E.mkConst @@ Names.Id.Map.find n coq_ctx.name2db
          with Not_found ->
            assert(List.mem n coq_ctx.section);
            state, in_elpi_gr ~depth state (G.VarRef n)
         end
    | C.Meta _ -> nYI "constr2lp: Meta"
    | C.Evar (k,args) ->
        (* the evar is created at the depth the conversion is called, not at
          the depth at which it is found *)
         let state, elpi_uvk, _, gsl_t = in_elpi_evar ~calldepth k state in
         gls := gsl_t @ !gls;
         let args = Evd.expand_existential sigma (k, args) in
         let section_len =
           List.length (section_ids_of_evar ~env:(get_section_env state) sigma k) in
         let argno = List.length args - section_len in
         if (argno < 0) then 
            nYI "constr2lp: cleared section variables";
         let args = CList.firstn argno args in
         let state, args = CList.fold_left_map (aux ~depth env) state args in
         state, E.mkUnifVar elpi_uvk ~args:(List.rev args) state
    | C.Sort s ->
         let state, s, gl = in_elpi_sort ~depth coq_ctx API.RawData.no_constraints state (EC.ESorts.kind sigma s) in
         gls := gl @ !gls;
         state, s
    | C.Cast (t,_,ty0) ->
         let state, t = aux ~depth env state t in
         let state, ty = aux ~depth env state ty0 in
         let env = EConstr.push_rel Context.Rel.Declaration.(LocalAssum(EConstr.anonR,ty0)) env in
         let state, self = aux ~depth:(depth+1) env state (EC.mkRel 1) in
         state, in_elpi_let EConstr.anonR t ty self
    | C.Prod(n,s0,t) ->
         let state, s = aux ~depth env state s0 in
         let env = EConstr.push_rel Context.Rel.Declaration.(LocalAssum(n,s0)) env in
         let state, t = aux ~depth:(depth+1) env state t in
         state, in_elpi_prod n s t
    | C.Lambda(n,s0,t) ->
         let state, s = aux ~depth env state s0 in
         let env = EConstr.push_rel Context.Rel.Declaration.(LocalAssum(n,s0)) env in
         let state, t = aux ~depth:(depth+1) env state t in
         state, in_elpi_lam n s t
    | C.LetIn(n,b0,s0,t) ->
         let state, b = aux ~depth env state b0 in
         let state, s = aux ~depth env state s0 in
         let env = EConstr.push_rel Context.Rel.Declaration.(LocalDef(n,b0,s0)) env in
         let state, t = aux ~depth:(depth+1) env state t in
         state, in_elpi_let n b s t
    | C.App(hd,args) ->
         let state, hd = aux ~depth env state hd in
         let state, args = CArray.fold_left_map (aux ~depth env) state args in
         state, in_elpi_app ~depth hd args
    | C.Const(c,i) when Global.is_polymorphic (G.ConstRef c) ->
         state, in_elpi_poly_gr_instance ~depth state (G.ConstRef c) (EC.EInstance.kind sigma i)
    | C.Const(c,i) ->
         state, in_elpi_gr ~depth state (G.ConstRef c)
    | C.Ind (ind, i) when Global.is_polymorphic (G.IndRef ind) ->
         state, in_elpi_poly_gr_instance ~depth state (G.IndRef ind) (EC.EInstance.kind sigma i)
    | C.Ind (ind, i) ->
         state, in_elpi_gr ~depth state (G.IndRef ind)
    | C.Construct (construct, i) when Global.is_polymorphic (G.ConstructRef construct) ->
         let gref = G.ConstructRef construct in
         state, in_elpi_poly_gr_instance ~depth state gref (EC.EInstance.kind sigma i)
    | C.Construct (construct, i) ->
         state, in_elpi_gr ~depth state (G.ConstructRef construct)
    | C.Case(ci, u, pms, rt, iv, t, bs) ->
         let (_, (rt,_), _, t, bs) = EConstr.expand_case env sigma (ci, u, pms, rt, iv, t, bs) in
         let state, t = aux ~depth env state t in
         let state, rt = aux ~depth env state rt in
         let state, bs = CArray.fold_left_map (aux ~depth env) state bs in
         state,
         in_elpi_match (*ci_ind ci_npar ci_cstr_ndecls ci_cstr_nargs*) t rt
           (Array.to_list bs)
    | C.Fix(([| rarg |],_),([| name |],[| typ0 |], [| bo |])) ->
         let state, typ = aux ~depth env state typ0 in
         let env = EConstr.push_rel Context.Rel.Declaration.(LocalAssum(name,typ0)) env in
         let state, bo = aux ~depth:(depth+1) env state bo in
         state, in_elpi_fix name rarg typ bo
    | C.Fix((rargs, focus_idx),(names, tys, bos)) ->
         let names = Array.to_list names in
         let tys = Array.to_list tys in
         let rargs = Array.to_list rargs in
         let (n,state,env), names_rnos_tys =
           CList.fold_left_map (fun (n,state,env) ((name,rno),typ0) ->
             let state,typ = aux ~depth env state typ0 in
             let typ = U.move ~from:depth ~to_:(depth+n) typ in
             let env = EConstr.push_rel Context.Rel.Declaration.(LocalAssum(name,typ0)) env in
             (n+1,state,env), (name, rno, typ))
           (0,state,env) (List.combine (List.combine names rargs) tys) in
         let state, bos = CArray.fold_left_map (aux ~depth:(depth+n) env) state bos in
         state, in_elpi_mfix names_rnos_tys focus_idx (Array.to_list bos)
    | C.Proj(p,_,t) ->
         let state, t = aux ~depth env state t in
         let state, p = in_elpi_primitive ~depth state (Projection p) in
         state, in_elpi_app ~depth p [|t|]
    | C.CoFix(_,([| name |],[| typ0 |], [| bo |])) ->
         let state, typ = aux ~depth env state typ0 in
         let env = EConstr.push_rel Context.Rel.Declaration.(LocalAssum(name,typ0)) env in
         let state, bo = aux ~depth:(depth+1) env state bo in
         state, in_elpi_cofix name typ bo
    | C.CoFix(focus_idx,(names, tys, bos)) ->
         let names = Array.to_list names in
         let tys = Array.to_list tys in
         let (n,state,env), names_tys =
           CList.fold_left_map (fun (n,state,env) (name,typ0) ->
             let state,typ = aux ~depth env state typ0 in
             let typ = U.move ~from:depth ~to_:(depth+n) typ in
             let env = EConstr.push_rel Context.Rel.Declaration.(LocalAssum(name,typ0)) env in
             (n+1,state,env), (name, typ))
           (0,state,env) (List.combine names tys) in
         let state, bos = CArray.fold_left_map (aux ~depth:(depth+n) env) state bos in
         state, in_elpi_mcofix names_tys focus_idx (Array.to_list bos)
    | x -> in_elpi_primitive_value ~depth ~env ~sigma state x
  in
  debug Pp.(fun () ->
      str"term2lp: depth=" ++ int depth ++
      str " ctx=" ++ pp_coq_ctx coq_ctx state ++
      str " term=" ++Printer.pr_econstr_env (get_global_env state) (get_sigma state) t);
  let state, t = aux ~depth coq_ctx.env state t in
  debug Pp.(fun () -> str"term2lp (out): " ++ str (pp2string (P.term depth) t));
  state, t, !gls

and under_coq2elpi_ctx ~calldepth state ctx ?(mk_ctx_item=fun decl -> mk_pi_arrow decl) kont =
  let open Context.Named.Declaration in
  let gls = ref [] in
  let rec aux i ~depth coq_ctx state = function
    | [] -> state, coq_ctx
    | LocalAssum (name, ty) as e :: rest ->
        let name = Context.map_annot (fun x -> Name x) name in
        let state, ty, gls_ty = constr2lp coq_ctx ~calldepth ~depth:(depth+1) state ty in
        gls := gls_ty @ !gls;
        let hsrc = mk_decl ~depth name ~ty in
        let hyp = { E.hsrc ; hdepth = depth + 1 } in
        let coq_ctx = push_coq_ctx_proof depth (e,hyp) coq_ctx in
        aux (succ i) ~depth:(depth+1) coq_ctx state rest
      | LocalDef (name,bo,ty) as e :: rest ->
        let name = Context.map_annot (fun x -> Name x) name in
        let state, ty, gls_ty = constr2lp coq_ctx ~calldepth ~depth:(depth+1) state ty in
        let state, bo, gls_bo = constr2lp coq_ctx ~calldepth ~depth:(depth+1) state bo in
        gls := gls_ty @ gls_bo @ !gls;
        let hsrc = mk_def ~depth name ~bo ~ty in
        let hyp = { E.hsrc ; hdepth = depth + 1 } in
        let coq_ctx = push_coq_ctx_proof depth (e,hyp) coq_ctx in
        aux (succ i) ~depth:(depth+1) coq_ctx state rest
  in
  let state, coq_ctx =
    aux 0 ~depth:calldepth (empty_conv_context ~options:(default_options ()) state) state (List.rev ctx) in
  let state, t, gls_t = kont coq_ctx ~depth:(calldepth + List.length coq_ctx.hyps) state in
  gls := gls_t @ !gls;
  let t = List.fold_left (fun rest hyp -> mk_ctx_item hyp.E.hsrc rest) t coq_ctx.hyps in
  state, t, !gls
  
and in_elpi_evar_concl ?args evar_concl ~raw_uvar elpi_evk coq_ctx ~calldepth ~depth state =
  let state, evar_concl, gls_evar_concl = constr2lp coq_ctx ~calldepth ~depth state evar_concl in
  let args = match args with
    | Some args -> args
    | None -> CList.init coq_ctx.proof_len (fun i -> E.mkConst @@ i + calldepth) in
  debug Pp.(fun () -> str"in_elpi_evar_concl: moving Ctx down to" ++ int depth);
  let hyps = List.map (fun { E.hsrc = ctx_entry; hdepth = from } ->
    U.move ~from ~to_:depth ctx_entry) coq_ctx.hyps
    |> U.list_to_lp_list in
  state, hyps,
  (E.mkUnifVar raw_uvar ~args state),
  (E.mkUnifVar elpi_evk ~args state),
  evar_concl, gls_evar_concl

and in_elpi_solved_evar evar_body evar_concl coq_ctx ~calldepth ~depth state =
  let state, evar_body, gls_evar_body  = constr2lp coq_ctx ~calldepth ~depth state evar_body in
  let state, evar_concl, gls_evar_concl = constr2lp coq_ctx ~calldepth ~depth state evar_concl in
  debug Pp.(fun () -> str"in_elpi_solved_evar: moving Ctx down to" ++ int depth);
  let hyps = List.map (fun { E.hsrc = ctx_entry; hdepth = from } ->
    U.move ~from ~to_:depth ctx_entry) coq_ctx.hyps
    |> U.list_to_lp_list in
  state, hyps, evar_body, evar_concl, gls_evar_body @ gls_evar_concl

and in_elpi_evar_info ~calldepth ~env ~sigma ctx ~raw_ev:elpi_revk elpi_evk evar_concl state =
  under_coq2elpi_ctx ~mk_ctx_item:(fun _ -> mk_pi) ~calldepth state ctx (fun coq_ctx ~depth state ->
    let state, hyps, raw_ev, ev, ty, gls =
      in_elpi_evar_concl evar_concl ~raw_uvar:elpi_revk elpi_evk coq_ctx
        ~calldepth ~depth state in
    state, E.mkApp declare_evc hyps [raw_ev; ty; ev], gls)

and in_elpi_evar ~calldepth k state =
  debug Pp.(fun () -> str"in_elpi_evar:" ++ Evar.print k);
  try
    let elpi_raw_evk, elpi_evk = UVMap.elpi k state in
    debug Pp.(fun () ->
        str"in_elpi_evar: known " ++
        Evar.print k ++ str" as " ++ str(F.Elpi.show elpi_evk));
    state, elpi_evk, elpi_raw_evk, []
  with Not_found ->
    let state, elpi_evk = F.Elpi.make state in
    let state, elpi_raw_evk = F.Elpi.make state in
    let state, gls = in_elpi_fresh_evar ~calldepth k ~raw_ev:elpi_raw_evk elpi_evk state in
    state, elpi_evk, elpi_raw_evk, gls

and in_elpi_fresh_evar ~calldepth k ~raw_ev elpi_evk state =
    let state = UVMap.add k raw_ev elpi_evk state in
    state, [DeclareEvar(k,calldepth,raw_ev,elpi_evk)]
;;

let rec postprocess_DeclareEvar calldepth k raw_ev elpi_evk state =
  let { sigma; global_env } as e = S.get engine state in
  debug Pp.(fun () -> str"in_elpi_fresh_evar: unknown " ++ Evar.print k ++ str " <-> " ++ str(pp2string (P.term calldepth) (E.mkUnifVar raw_ev ~args:[] state)) ++ cut () ++
    str (UVMap.show state));
  let evar_concl, ctx, _ = info_of_undefined_evar ~env:(get_section_env state) ~sigma k in
  let state, evar_decl, gls = in_elpi_evar_info ~calldepth ~env:global_env ~sigma ctx ~raw_ev elpi_evk evar_concl state in
  debug Pp.(fun () -> str"in_elpi_fresh_evar: new decl at depth:" ++ int calldepth ++ str" for " ++ Evar.print k ++ str " <-> " ++ str(pp2string (P.term calldepth) (E.mkUnifVar raw_ev ~args:[] state)) ++ cut () ++
    str(pp2string (P.term calldepth) evar_decl));
  let state, gls = generate_actual_goals state gls in
  state, gls @ [API.RawData.RawGoal evar_decl]

and generate_actual_goals state = function
  | [] -> state, []
  (* We reset the UVmap when we change Coq's global state *)
  | DeclareEvar (k,_,_,_) :: rest when not (UVMap.mem_host k state) -> generate_actual_goals state rest

  | DeclareEvar(k,calldepth,raw_ev,elpi_evk) :: rest ->
      let state, gls1 = postprocess_DeclareEvar calldepth k raw_ev elpi_evk state in
      let state, rest = generate_actual_goals state rest in
      state, gls1 @ rest
  | RmEvar (k,raw_ev,ev) :: rest ->
      let state, rest = generate_actual_goals state rest in
      (*let state = UVMap.remove_host k state in*)
      state, API.RawData.RawGoal (E.mkAppGlobalL rm_evarc [raw_ev; ev]) :: rest
  | (API.Conversion.Unify _ | API.RawData.RawGoal _) as x :: xs ->
      let state, xs = generate_actual_goals state xs in
      state, x :: xs
  | _ -> assert false

let prepend_removals l =
  let removals, rest = List.partition (function RmEvar _ -> true | _ -> false) l in
  removals @ rest

let () = E.set_extra_goals_postprocessing ~descriptor:interp_hoas (fun l state ->
  generate_actual_goals state
    (prepend_removals
      (cancel_opposites Evar.Set.empty (removals_of Evar.Set.empty l) l)))

(* ********************************* }}} ********************************** *)

(* {{{ HOAS : elpi -> Constr.t * Evd.evar_map ***************************** *)

let poly_ctx_size_of_gref env gr =
  let open Names.GlobRef in
  match gr with
  | VarRef _ -> 0, 0
  | ConstRef c ->
    let cb = Environ.lookup_constant c env in
    let univs = Declareops.constant_polymorphic_context cb in
    UVars.AbstractContext.size univs
  | IndRef ind ->
    let (mib,_ as specif) = Inductive.lookup_mind_specif env ind in
    let univs = Declareops.inductive_polymorphic_context mib in
    UVars.AbstractContext.size univs
  | ConstructRef cstr ->
    let (mib,_ as specif) =
      Inductive.lookup_mind_specif env (inductive_of_constructor cstr) in
    let univs = Declareops.inductive_polymorphic_context mib in
    UVars.AbstractContext.size univs

let mk_global state gr inst_opt = S.update_return engine state (fun x ->
  match inst_opt with
  | None ->
      let sigma, t = EConstr.fresh_global x.global_env x.sigma gr in
      let _, i = EConstr.destRef sigma t in
      { x with sigma }, (t, Some (EConstr.EInstance.kind sigma i))
  | Some ui ->
      let expected = poly_ctx_size_of_gref x.global_env gr in
      let actual = UVars.Instance.length ui in
      if not (UVars.eq_sizes expected actual) then begin
        let plen (qlen,ulen) = Pp.(prlist_with_sep (fun () -> str ", ") int [qlen;ulen]) in
        elpi_type_error Pp.(string_of_ppcmds
          (str"Global reference " ++ Printer.pr_global gr ++
           str " takes a univ-instance of size " ++ plen expected ++
           str " but was given an instance of size " ++ plen actual))
      end;
      let i = EConstr.EInstance.make ui in
      x, (EConstr.mkRef (gr,i), None)
) |> (fun (x,(y,z)) -> x,y,z)

[%%if coq = "9.0" || coq = "9.1"]
let merge_universe_context_set rigid sigma uctx =
  Evd.merge_context_set rigid sigma uctx
[%%else]
let merge_universe_context_set rigid sigma uctx =
  Evd.merge_universe_context_set rigid sigma uctx
[%%endif]

let body_of_constant state c inst_opt = S.update_return engine state (fun x ->
  match
    Global.body_of_constant_body (Library.indirect_accessor[@alert "-deprecated"]) (Environ.lookup_constant c x.global_env)
  with
  | Some (bo, priv, ctx) ->
     let sigma, c = fresh_global_instance ~rigid:Evd.univ_rigid x.global_env x.sigma (ConstRef c) ?names:inst_opt in
     let c, inst = Constr.destConst c in
     let bo = Vars.subst_instance_constr inst bo in
     let sigma = match priv with
     | Opaqueproof.PrivateMonomorphic () -> sigma
     | Opaqueproof.PrivatePolymorphic ctx ->
      let ctx = Util.on_snd (subst_univs_constraints (snd (UVars.make_instance_subst inst))) ctx in
      merge_universe_context_set Evd.univ_rigid sigma ctx
     in
     { x with sigma }, (Some (EConstr.of_constr bo), Some inst)
  | None -> x, (None, None)) |> (fun (x,(y,z)) -> x,y,z)

let evar_arity k state =
  let EvarInfo info = Evd.find (S.get engine state).sigma k in
  let filtered_hyps = Evd.evar_filtered_hyps info in
  List.length (Environ.named_context_of_val filtered_hyps)

(* This is random: u < v /\ u <= FOO.123 /\ FOO.123 <= u ===>
                   u < FOO.123
   even if u is a binder, and FOO.123 is not.
   Hence this is disabled. *)
let minimize_universes state = state (*
  S.update engine state (fun ({ sigma } as x) ->
    { x with sigma = Evd.minimize_universes sigma })
*)

let is_sort ~depth x =
  match E.look ~depth x with
  | E.App(s,_,[]) -> sortc == s
  | _ -> false

let is_prod ~depth x =
  match E.look ~depth x with
  | E.App(s,_,[ty;bo]) when prodc == s ->
    begin match E.look ~depth bo with
    | E.Lam bo -> Some(ty,bo)
    | _ -> None end
  | _ -> None

let is_let ~depth x =
  match E.look ~depth x with
  | E.App(s,_,[ty;d;bo]) when letc == s ->
    begin match E.look ~depth bo with
    | E.Lam bo -> Some(ty,d,bo)
    | _ -> None end
  | _ -> None
  

let is_lam ~depth x =
  match E.look ~depth x with
  | E.App(s,_,[ty;bo]) when lamc == s ->
    begin match E.look ~depth bo with
    | E.Lam bo -> Some(ty,bo)
    | _ -> None end
  | _ -> None

let pp_cst fmt { E.goal = (depth,concl); context } =
  Format.fprintf fmt "%d |> %a |- %a" depth
    (P.list (fun fmt { E.hdepth; E.hsrc } ->
        Format.fprintf fmt "%d:%a" hdepth (P.term hdepth) hsrc) ", ")
      context
     (P.term depth) concl

let find_evar var csts =
  csts |> CList.find_map_exn (fun ({ E.goal = (depth,concl); context } as cst) ->
    match E.look ~depth concl with
    | E.App(c,x,[ty;rx]) when c == evarc ->
        begin match E.look ~depth x, E.look ~depth rx with
        | E.UnifVar(raw,args), E.UnifVar(r,_) when F.Elpi.(equal raw var || equal r var) ->
          debug Pp.(fun () ->
              str"lp2term: evar: found relevant constraint: " ++
              str(pp2string pp_cst cst)); 
          Some r
        | _ -> None end
    | _ -> None) 

let preprocess_context visible context =
  let select_ctx_entries visible ({ E.hdepth = depth; E.hsrc = t } as h) =
    let isVisibleConst t = match E.look ~depth t with E.Const i -> visible i | _ -> false in
    let destConst t = match E.look ~depth t with E.Const x -> x | _ -> assert false in
    match E.look ~depth t with
    | E.App(c,v,[name;ty]) when c == declc && isVisibleConst v ->
       Some (destConst v, depth, h, `Decl(name,ty))
    | E.App(c,v,[name;ty;bo]) when c == defc && isVisibleConst v ->
       Some (destConst v, depth, h, `Def (name,ty,bo))
    | _ ->
      debug Pp.(fun () ->
          str "skip entry" ++
          str(pp2string (P.term depth) t));
      None
  in
  let ctx_hyps = CList.map_filter (select_ctx_entries visible) context in
  let dbl2ctx =
    List.fold_right (fun (i,d,t,e) m ->
      if Int.Map.mem i m
      then err Pp.(str "Duplicate context entry for " ++
                  str(pp2string (P.term d) (E.mkConst i)))
      else Int.Map.add i (d,t,e) m)
    ctx_hyps Int.Map.empty in
  dbl2ctx

let rec dblset_of_canonical_ctx ~depth acc = function
  | [] -> acc
  | x :: xs ->
      match E.look ~depth x with
      | E.Const i -> dblset_of_canonical_ctx ~depth (Int.Set.add i acc) xs
      | _ -> err Pp.(str"HOAS: non canonical constraint, the evar is applied to:" ++
                      str(pp2string (P.term depth) x))

let find_evar_decl var csts =
  csts |> CList.find_map_exn (fun ({ E.goal = (depth,concl); context } as cst) ->
    match E.look ~depth concl with
    | E.App(c,x,[ty;rx]) when c == evarc ->
        begin match E.look ~depth x, E.look ~depth rx with
        | E.UnifVar(raw,args_raw), E.UnifVar(r,args) when F.Elpi.(equal raw var || equal r var) ->
          debug Pp.(fun () ->
              str"lp2term: evar: found relevant constraint: " ++
              str(pp2string pp_cst cst));
          let args = if F.Elpi.(equal raw var) then args_raw else args in
          let visible_set = dblset_of_canonical_ctx ~depth Int.Set.empty args in
          let dbl2ctx = preprocess_context (fun x -> Int.Set.mem x visible_set) context in
          Some (dbl2ctx, raw, r, (depth,ty), cst)
        | _ -> None end
    | _ -> None)

let analyze_scope ~depth coq_ctx args =
  let is_in_coq i =
    Int.Map.mem i coq_ctx.db2name || Int.Map.mem i coq_ctx.db2rel in
  let rec aux seen mask args needs_restriction deterministic = function
    | [] ->
        if needs_restriction then `NeedsRestriction (deterministic, List.rev mask)
        else `GoodToGo (List.rev args)
    | x :: xs ->
        match E.look ~depth x with
        | E.Const i ->
             let is_duplicate = E.Constants.Set.mem i seen in
             let keep = not is_duplicate && is_in_coq i in
             aux (E.Constants.Set.add i seen) (keep :: mask) (i::args)
               (needs_restriction || not keep) (deterministic && not is_duplicate) xs
        | _ -> aux seen (false :: mask) args true false xs
   in
      aux E.Constants.Set.empty [] [] false true args

module UIM = F.Map(struct
  type t = UVars.Instance.t
  let compare = compare_instances

  [%%if coq = "9.0" || coq = "9.1" || coq = "9.2"]
  let ppinst u = UVars.Instance.pr Sorts.QVar.raw_pr UnivNames.pr_level_with_global_universes u
  [%%else]
  let ppinst u = UVars.Instance.pr UnivNames.(sort_printer empty_binders) u
  [%%endif]

  let show x = Pp.string_of_ppcmds @@ ppinst x
  let pp fmt x = Format.fprintf fmt "%a" Pp.pp_with (ppinst x)
end)
    
let uim = S.declare_component ~name:"rocq-elpi:evar-univ-instance-map" ~descriptor:interp_state
  ~pp:UIM.pp ~init:(fun () -> UIM.empty) ~start:(fun x -> x) ()
    
let in_coq_poly_gref ~depth ~origin ~failsafe s t i =
  let open API.Conversion in
  let uinstance_readback s i t =
    match E.look ~depth i with
    | E.UnifVar (b, args) ->
      let m = S.get uim s in
      begin try
        let u = UIM.host b m in
        s, u, []
      with Not_found ->
        let s, u = fresh_global_instance_in_state ~rigid:UState.univ_flexible_alg s t in
        let u =
          match C.kind u with
          | C.Const (_, u) -> u
          | C.Ind (_, u) -> u
          | C.Construct (_, u) -> u
          | _ -> assert false
        in
        let s = S.update uim s (UIM.add b u) in
        let s, prune_ev = prune_uvar s b args in
        s, u, [prune_ev; API.Conversion.Unify (E.mkUnifVar b ~args s,uinstancein u)]
      end
    | _ -> uinstance.readback ~depth s i
  in
  try
    let s, t, gls1 = gref.readback ~depth s t in
    assert_in_coq_gref_consistent ~poly:true t;
    let s, i, gls2 = uinstance_readback s i t in
    assert (gls1 = []);
    s, t, i, gls2
  with API.Conversion.TypeErr _ ->
    if failsafe then
      s, Rocqlib.lib_ref "elpi.unknown_gref", UVars.Instance.empty, []
    else
      let open Pp in
      err ?loc:None @@
        str "The term " ++ str (pp2string (P.term depth) origin) ++
        str " cannot be represented in Coq since its gref or univ-instance part is illformed"


type global_or_pglobal =
  | Global of E.term option
  | PGlobal of E.term option * UVars.Instance.t option
  | NotGlobal
  | Var

let is_global_or_pglobal ~depth t =
  let do_gr x =
    match E.look ~depth x with
    | E.UnifVar _ -> None
    | _ -> Some x in
  let do_ui x =
    match E.look ~depth x with
    | E.CData c when isuinstance c -> Some (uinstanceout c)
    | _ -> None in
  match E.look ~depth t with
  | E.App(c,gr,[]) when c == globalc -> (Global(do_gr gr))
  | E.App(c,gr,[]) when c == pglobalc -> (PGlobal(do_gr gr, None))
  | E.App(c,gr,[ui]) when c == pglobalc -> (PGlobal(do_gr gr, do_ui ui))
  | E.UnifVar _ -> Var
  | _ -> NotGlobal
  

let rec of_elpi_ctx ~calldepth syntactic_constraints depth dbl2ctx state initial_coq_ctx =

  let aux coq_ctx depth state t =
    lp2constr ~calldepth syntactic_constraints coq_ctx ~depth state t
  in
  let of_elpi_ctx_entry id dbl coq_ctx ~depth e state =
    match e with
    | `Decl(name_hint,ty) ->
        debug Pp.(fun () -> str "decl name (hint/actual): " ++ str(pp2string (P.term depth) name_hint) ++ spc () ++ Id.print (Context.binder_name id));
        debug Pp.(fun () -> str "decl ty: " ++ str(pp2string (P.term depth) ty));
        let state, ty, gls = aux coq_ctx depth state ty in
        state, Context.Named.Declaration.LocalAssum(id,ty), gls
    | `Def(name_hint,ty,bo) ->
        debug Pp.(fun () -> str "def name (hint/actual): " ++ str(pp2string (P.term depth) name_hint) ++ spc () ++ Id.print (Context.binder_name id));
        debug Pp.(fun () -> str "def ty: " ++ str(pp2string (P.term depth) ty));
        debug Pp.(fun () -> str "def bo: " ++ str(pp2string (P.term depth) bo));
        let state, ty, gl1 = aux coq_ctx depth state ty in
        let state, bo, gl2 = aux coq_ctx depth state bo in
        state, Context.Named.Declaration.LocalDef(id,bo,ty), gl1 @ gl2
  in
  let of_elpi_ctx_entry_name dbl names ~depth state e =
    match e with
    | `Decl(name_hint,_) -> in_coq_fresh_annot_id ~depth ~names dbl state name_hint
    | `Def(name_hint,_,_) -> in_coq_fresh_annot_id ~depth ~names dbl state name_hint
  in
  let rec build_ctx_entry coq_ctx state gls = function
    | [] -> state, coq_ctx, List.(concat (rev gls))
    | (i,id,d,h,e) :: rest ->
      debug Pp.(fun () -> str "<<< context entry for DBL "++ int i ++ str" at depth" ++ int d);
      let state, e, gl1 = of_elpi_ctx_entry id i coq_ctx ~depth:d e state in
      debug Pp.(fun () -> str "<<< context entry for DBL "++ int i ++ str" at depth" ++ int d);
      let coq_ctx = push_coq_ctx_proof i (e,h) coq_ctx in
      build_ctx_entry coq_ctx state (gl1 :: gls) rest
  in
  (* we go from the bottom (most recent addition) to the top in order to
     give precedence to the name recently introduced *)
  let rec ctx_entries_names names i state =
    if i < 0 then state, [], []
    else (* context entry for the i-th variable *)
      if not (Int.Map.mem i dbl2ctx)
      then ctx_entries_names names (i - 1) state
      else
        let d, t, e = Int.Map.find i dbl2ctx in
        let state, id, gl = of_elpi_ctx_entry_name i names ~depth:d state e in
        let names = Id.Set.add (Context.binder_name id) names in
        let state, res, gls = ctx_entries_names names (i - 1) state in
        state, (i,id,d,t,e) :: res, gl :: gls
  in
    let state, names, gls = ctx_entries_names initial_coq_ctx.names(depth-1) state in
    List.rev names |> (* we need to readback the context from top to bottom *)
    build_ctx_entry initial_coq_ctx state []

(* ***************************************************************** *)
(* <-- depth -->                                                     *)
(* names |- pis |- t                                                 *)
(*   |        \- lp fresh constans                                   *)
(*   \- proof_ctx                                                    *)
(* ***************************************************************** *)

and lp2constr ~calldepth syntactic_constraints coq_ctx ~depth state ?(on_ty=false) t =
  let aux = lp2constr ~calldepth syntactic_constraints coq_ctx in
  let aux_lam coq_ctx ~depth s t = match E.look ~depth t with
  | E.Lam t -> lp2constr ~calldepth syntactic_constraints coq_ctx ~depth:(depth+1) s t
  | E.UnifVar(r,args) ->
       lp2constr ~calldepth syntactic_constraints coq_ctx ~depth:(depth+1) s
         (E.mkUnifVar r ~args:(List.map (U.move ~from:depth ~to_:(depth+1)) args @ [E.mkConst depth]) state)
  | _ -> err Pp.(str"HOAS: expecting a lambda, got: " ++ str(pp2string (P.term depth) t))
  in
  debug Pp.(fun () -> str"lp2term@" ++ int depth ++ str":" ++ str(pp2string (P.term depth) t));
  match E.look ~depth t with
  | E.App(c,t,[loc]) when locatedc == c ->
      let state, t, gls = aux ~depth state ~on_ty t in
      begin match S.get skeleton_locs state, E.look ~depth loc with
      | Some (n, m), E.CData l when CD.is_loc l && not (EC.isLambda (get_sigma state) t) ->
          (* match branches and fix bodies must be lambdas, we don't locate them *)
          let m = Int.Map.add n (to_coq_loc (CD.to_loc l)) m in
          let state = S.set skeleton_locs state (Some (n+1, m)) in
          state, EC.mkApp (located_marker (), [|EC.mkInt (Uint63.of_int n); t|]), gls
      | _ -> state, t, gls
      end
  | E.App(s,p,[]) when sortc == s ->
      let state, u, gsl = sort.API.ContextualConversion.readback ~depth coq_ctx syntactic_constraints state p in
      state, EC.mkSort (EC.ESorts.make u), gsl
 (* constants *)
  | E.App(c,d,[]) when globalc == c ->
     let state, gr = in_coq_gref ~depth ~origin:t ~failsafe:coq_ctx.options.failsafe state d in
     begin match gr with
     | G.VarRef x -> state, EC.mkVar x, []
     | G.ConstRef x -> state, EC.UnsafeMonomorphic.mkConst x, []
     | G.ConstructRef x -> state, EC.UnsafeMonomorphic.mkConstruct x, []
     | G.IndRef x -> state, EC.UnsafeMonomorphic.mkInd x, []
     end
  | E.App(c,d,[i]) when pglobalc == c ->
    let state, gr, i, gls =
      in_coq_poly_gref ~depth ~origin:t ~failsafe:coq_ctx.options.failsafe state d i in
    begin match gr with
    | G.VarRef x -> assert false
    | G.ConstRef x -> state, EC.mkConstU (x, EC.EInstance.make i), gls
    | G.ConstructRef x -> state, EC.mkConstructU (x, EC.EInstance.make i), gls
    | G.IndRef x -> state, EC.mkIndU (x, EC.EInstance.make i), gls
    end
 (* binders *)
  | E.App(c,name,[s;t]) when lamc == c || prodc == c ->
      let state, name, gl0 = in_coq_fresh_annot_name ~depth ~coq_ctx depth name state in
      let state, s, gl1 = aux ~depth state ~on_ty:true s in
      let coq_ctx = push_coq_ctx_local depth (Context.Rel.Declaration.LocalAssum(name,s)) coq_ctx in
      let state, t, gl2 = aux_lam coq_ctx ~depth state t in
      if lamc == c then state, EC.mkLambda (name,s,t), gl0 @ gl1 @ gl2
      else state, EC.mkProd (name,s,t), gl0 @ gl1 @ gl2
  | E.App(c,name,[s;b;t]) when letc == c ->
      let state, name, gl0 = in_coq_fresh_annot_name ~depth ~coq_ctx depth name state in
      let state, s, gl1 = aux ~depth state ~on_ty:true s in
      let state, b, gl2 = aux ~depth state b in
      let coq_ctx = push_coq_ctx_local depth (Context.Rel.Declaration.LocalDef(name,b,s)) coq_ctx in
      let state, t, gl3 = aux_lam coq_ctx ~depth state t in
      if EC.eq_constr (get_sigma state) t (EC.mkRel 1) then
        state, EC.mkCast (b,Constr.DEFAULTcast,s), gl0 @ gl1 @ gl2 @ gl3
      else
        state, EC.mkLetIn (name,b,s,t), gl0 @ gl1 @ gl2 @ gl3
      
  | E.Const n ->
                  
     if n >= 0 then
       try state, EC.mkVar(Int.Map.find n coq_ctx.db2name), []
       with Not_found ->
         try state, EC.mkRel(coq_ctx.local_len - Int.Map.find n coq_ctx.db2rel + 1), []
         with Not_found -> 
          if coq_ctx.options.failsafe then
            let hole = EConstr.of_constr (UnivGen.constr_of_monomorphic_global (Global.env ()) (Rocqlib.lib_ref "elpi.unknown_gref")) in
            state, hole, []
          else      
           err Pp.(hov 0 (str"Bound variable " ++ str (E.Constants.show n) ++
             str" not found in the Coq context:" ++ cut () ++
             pr_coq_ctx coq_ctx (get_sigma state) ++ cut () ++
             str"Did you forget to load some hypotheses with => ?"))
     else
        err Pp.(str"lp2constr: wrong constant: " ++ int n ++ str " " ++ str (E.Constants.show n))

 (* app *)
  | E.App(c,x,[]) when appc == c -> begin
       match U.lp_list_to_list ~depth x with
       | x :: xs -> begin
          match E.look ~depth x, xs with
          | E.App(c,p,[]), i :: xs when primitivec == c ->
              let state, p, gls = primitive_value.API.Conversion.readback ~depth state p in
              begin match p with
              | Projection p ->
                  let state, i, gl1 = aux ~depth state i in
                  let state, xs, gl2 = API.Utils.map_acc (aux ~depth ~on_ty:false) state xs in
                  (* let state, rv = fresh_relevance_variable state in *)
                  let rv = EC.ERelevance.relevant in
                  state, EC.mkApp (EC.mkProj (p,rv,i),Array.of_list xs), gls @ gl1 @ gl2
              | _ ->  err Pp.(str"not a primitive projection:" ++ str (E.Constants.show c))
              end
          | x, _ ->
              let state, x, gl1 = aux ~depth state (E.kool x) in
              let state, xs, gl2 = API.Utils.map_acc (aux ~depth ~on_ty:false) state xs in
              state, EC.mkApp (x, Array.of_list xs), gl1 @ gl2
          end
       | _ -> elpi_type_error "the app term constructor expects a non empty list"
       end
  
  (* match *)
  | E.App(c,t,[rt;bs]) when matchc == c ->
      let state, t, gl1 = aux ~depth state t in
      let state, rt, gl2 = aux ~depth state rt in
      let state, bt, gl3 =
        API.Utils.map_acc (aux ~depth ~on_ty:false) state (U.lp_list_to_list ~depth bs) in
      let ind =
        (* XXX fixme reduction *)
        let { sigma } = S.get engine state in
        let rec aux t o = match EC.kind sigma (strip_located_marker sigma t) with
          | C.Lambda(n,s,t) -> aux t (`SomeTerm (n,s))
          | _ -> match o with
            | `None ->
                if List.length bt = 1 then `None
                else CErrors.anomaly Pp.(str "match on unknown, non singleton, inductive")
            | `SomeTerm (n,t) as x ->
               match safe_destApp sigma (strip_located_marker sigma t) with
               | C.Ind i, _ -> `SomeInd (fst i)
               | _ ->
                if List.length bt = 1 then x
                else CErrors.anomaly Pp.(str "match on unknown, non singleton, inductive")
        in
          aux rt `None in
      let default_case_info () =
        let unknown_ind_cinfo = Inductiveops.make_case_info (get_global_env state)
            begin match Rocqlib.lib_ref "elpi.unknown_inductive" with
            | GlobRef.IndRef i -> i
            | _ -> assert false end
            C.LetStyle in
        let ci_pp_info = unknown_ind_cinfo.Constr.ci_pp_info in
        { unknown_ind_cinfo with Constr.ci_pp_info} in
      let { sigma } = S.get engine state in
      begin match ind with
      | `SomeInd ind ->
          let ci = Inductiveops.make_case_info (get_global_env state) ind C.MatchStyle in
          let state, rv = fresh_relevance_variable state in
          state, EC.mkCase (EConstr.contract_case (get_global_env state) sigma (ci,(rt,rv),C.NoInvert,t,Array.of_list bt)), gl1 @ gl2 @ gl3
      | `None -> CErrors.anomaly Pp.(str "non dependent match on unknown, non singleton, inductive")
      | `SomeTerm (n,rt) ->
          let ci = default_case_info () in
          let b =
            match bt with
            | [t] -> [||], t
            | _ -> assert false in
          let state, rv = fresh_relevance_variable state in
          state, EConstr.mkCase (ci,EConstr.EInstance.empty,[||],(([|n|],rt),rv),Constr.NoInvert,t,[|b|]), gl1 @ gl2 @ gl3
      end

 (* fix *)
  | E.App(c,name,[rno;ty;bo]) when fixc == c ->
      let state, name, gl0 = in_coq_fresh_annot_name ~depth ~coq_ctx depth name state in
      let state, ty, gl1 = aux ~depth state ~on_ty:true ty in
      let coq_ctx = push_coq_ctx_local depth (Context.Rel.Declaration.LocalAssum(name,ty)) coq_ctx in
      let state, bo, gl2 = aux_lam coq_ctx ~depth state bo in
      let rno = lp2int ~depth ~ctx:"fix" rno in
      state, EC.mkFix (([|rno|],0),([|name|],[|ty|],[|bo|])), gl0 @ gl1 @ gl2

 (* mfix *)
  | E.App(c,focus_lp,[rno;block_lp]) when mfixc == c ->
      (* mkFix's types live in outer_ctx (no self-refs); bodies use extended ctx. *)
      let outer_ctx = coq_ctx in
      let focus_idx = lp2int ~depth ~ctx:"mfix focus" focus_lp in
      let top_rno = lp2int ~depth ~ctx:"mfix rno" rno in
      let rec collect_ty ~depth state coq_ctx node defs gls_acc =
        match E.look ~depth node with
        | E.App(c2,name_lp,[rno_lp; ty_lp; rest_lam]) when mfix_tyc == c2 ->
          let state, name, gl0 = in_coq_fresh_annot_name ~depth ~coq_ctx depth name_lp state in
          let rno = lp2int ~depth ~ctx:"mfix-ty rno" rno_lp in
          let state, ty, gl =
            lp2constr ~calldepth syntactic_constraints outer_ctx
              ~depth state ~on_ty:true ty_lp in
          let coq_ctx = push_coq_ctx_local depth
            (Context.Rel.Declaration.LocalAssum(name,ty)) coq_ctx in
          let defs = (name, rno, ty) :: defs in
          let gls_acc = gl0 @ gl @ gls_acc in
          (match E.look ~depth rest_lam with
           | E.Lam body ->
             collect_ty ~depth:(depth+1) state coq_ctx body defs gls_acc
           | _ -> err Pp.(str"mfix: expected lambda in mfix-ty body"))
        | E.App(c2,bodies_lp,[]) when mfix_boc == c2 ->
          finish_mfix ~depth state coq_ctx (List.rev defs) bodies_lp gls_acc
        | _ -> err Pp.(str"mfix: expected mfix-ty or mfix-bo, got: " ++
                       str (P.Debug.show_term node))
      and finish_mfix ~depth state coq_ctx defs bodies_lp gls_acc =
        let n = List.length defs in
        if focus_idx < 0 || focus_idx >= n then
          err Pp.(str"mfix: focus index out of range: " ++ int focus_idx);
        let _, focus_rno, _ = List.nth defs focus_idx in
        if top_rno <> focus_rno then
          err Pp.(str"mfix: top-level rno " ++ int top_rno ++
                  str" does not match focused component rno " ++ int focus_rno);
        let body_list = U.lp_list_to_list ~depth bodies_lp in
        if List.length body_list <> n then
          err Pp.(str"mfix: expected " ++ int n ++ str" bodies, got " ++
                  int (List.length body_list));
        let state, coq_bodies, gls_bos =
          List.fold_left (fun (state, bos, gls) bo_lp ->
            let state, bo, gl =
              lp2constr ~calldepth syntactic_constraints coq_ctx
                ~depth state bo_lp in
            (state, bo :: bos, gl @ gls)
          ) (state, [], []) body_list
        in
        let coq_bodies = List.rev coq_bodies in
        let names = Array.of_list (List.map (fun (n,_,_) -> n) defs) in
        let rnos  = Array.of_list (List.map (fun (_,r,_) -> r) defs) in
        let typs  = Array.of_list (List.map (fun (_,_,t) -> t) defs) in
        state,
        EC.mkFix ((rnos, focus_idx),(names, typs, Array.of_list coq_bodies)),
        gls_acc @ gls_bos
      in
      collect_ty ~depth state coq_ctx block_lp [] []

 (* cofix *)
  | E.App(c,name,[ty;bo]) when cofixc == c ->
      let state, name, gl0 = in_coq_fresh_annot_name ~depth ~coq_ctx depth name state in
      let state, ty, gl1 = aux ~depth state ~on_ty:true ty in
      let coq_ctx = push_coq_ctx_local depth (Context.Rel.Declaration.LocalAssum(name,ty)) coq_ctx in
      let state, bo, gl2 = aux_lam coq_ctx ~depth state bo in
      state, EC.mkCoFix (0,([|name|],[|ty|],[|bo|])), gl0 @ gl1 @ gl2

 (* mcofix *)
  | E.App(c,focus_lp,[block_lp]) when mcofixc == c ->
      let outer_ctx = coq_ctx in
      let focus_idx = lp2int ~depth ~ctx:"mcofix focus" focus_lp in
      let rec collect_ty ~depth state coq_ctx node defs gls_acc =
        match E.look ~depth node with
        | E.App(c2,name_lp,[ty_lp; rest_lam]) when mcofix_tyc == c2 ->
          let state, name, gl0 = in_coq_fresh_annot_name ~depth ~coq_ctx depth name_lp state in
          let state, ty, gl =
            lp2constr ~calldepth syntactic_constraints outer_ctx
              ~depth state ~on_ty:true ty_lp in
          let coq_ctx = push_coq_ctx_local depth
            (Context.Rel.Declaration.LocalAssum(name,ty)) coq_ctx in
          let defs = (name, ty) :: defs in
          let gls_acc = gl0 @ gl @ gls_acc in
          (match E.look ~depth rest_lam with
           | E.Lam body -> collect_ty ~depth:(depth+1) state coq_ctx body defs gls_acc
           | _ -> err Pp.(str"mcofix: expected lambda in mcofix-ty body"))
        | E.App(c2,bodies_lp,[]) when mcofix_boc == c2 ->
          finish_mcofix ~depth state coq_ctx (List.rev defs) bodies_lp gls_acc
        | _ -> err Pp.(str"mcofix: expected mcofix-ty or mcofix-bo, got: " ++
                       str (P.Debug.show_term node))
      and finish_mcofix ~depth state coq_ctx defs bodies_lp gls_acc =
        let n = List.length defs in
        if focus_idx < 0 || focus_idx >= n then
          err Pp.(str"mcofix: focus index out of range: " ++ int focus_idx);
        let body_list = U.lp_list_to_list ~depth bodies_lp in
        if List.length body_list <> n then
          err Pp.(str"mcofix: expected " ++ int n ++ str" bodies, got " ++
                  int (List.length body_list));
        let state, coq_bodies, gls_bos =
          List.fold_left (fun (state, bos, gls) bo_lp ->
            let state, bo, gl =
              lp2constr ~calldepth syntactic_constraints coq_ctx
                ~depth state bo_lp in
            (state, bo :: bos, gl @ gls)
          ) (state, [], []) body_list
        in
        let coq_bodies = List.rev coq_bodies in
        let names = Array.of_list (List.map fst defs) in
        let typs  = Array.of_list (List.map snd defs) in
        state,
        EC.mkCoFix (focus_idx,(names, typs, Array.of_list coq_bodies)),
        gls_acc @ gls_bos
      in
      collect_ty ~depth state coq_ctx block_lp [] []

  | E.App(c,v,[]) when primitivec == c ->
      let state, v, gls = primitive_value.API.Conversion.readback ~depth state v in
      begin match v with
      | Uint63 i -> state, EC.mkInt i, gls
      | Float64 f -> state, EC.mkFloat f, gls
      | Pstring s -> state, eC_mkString s, gls
      | Projection p -> state, EC.UnsafeMonomorphic.mkConst (get_projection_constant (get_global_env state) (Projection.repr p)), gls
      | Parray (data,dflt,ty) -> state, EC.mkArray (canonical_array_einstance, data, dflt, econstr_of_array_element_ty (get_global_env state) ty), gls
      end

  (* evar *)
  | E.UnifVar (elpi_evk,args) as x ->
      debug Pp.(fun () ->
        str"lp2term: evar: calldepth:" ++ int calldepth ++ str" " ++
        str (pp2string (P.term depth) (E.kool x)) ++ spc () ++ str (UVMap.show state));
      if coq_ctx.options.hoas_holes = Some Implicit then
        (* If we don't apply the hole to the whole context Detyping will prune
           (in the binder name) variables that don't occur, and then Pretyping
           does not put the variables back in scope *)
        let hole = EConstr.of_constr (UnivGen.constr_of_monomorphic_global (Global.env ()) (Rocqlib.lib_ref "elpi.hole")) in
        let all_ctx = CArray.init coq_ctx.local_len (fun x -> EConstr.mkRel (x+1)) in
        (* We put another hole at the end to know how many arguments we added here *)
        let all_ctx = Array.append all_ctx [|hole|] in
        state, EConstr.mkApp(hole, all_ctx), []
      else
      begin try
        let ext_key = UVMap.host elpi_evk state in

        debug Pp.(fun () -> str"lp2term: evar: already in Coq: " ++ Evar.print ext_key);

        let state, args, gl1 = API.Utils.map_acc (aux ~depth ~on_ty:false) state args in
        let args = List.rev args in
        let section_args =
          let { sigma } = S.get engine state in
          section_ids_of_evar ~env:(get_section_env state) sigma ext_key |>
          List.map EC.mkVar in
        let arity = evar_arity ext_key state in
        let ev =
          let { sigma } = S.get engine state in
          let all_args = args @ section_args in
          let nargs = List.length all_args in
          if nargs > arity then
            let args1, args2 = CList.chop (nargs - arity) all_args in
            EC.mkApp(EC.mkLEvar sigma (ext_key, args2),
                       CArray.rev_of_list args1)
          else
            EC.mkLEvar sigma (ext_key, all_args) in

        state, ev, gl1
      with Not_found -> try
        let canonical_context, elpi_revkc, elpi_evkc, ty, relevant_constraint =
          find_evar_decl elpi_evk (E.constraints syntactic_constraints) in
        let state, k, gl1 =
          declare_evar_of_constraint ~calldepth elpi_revkc elpi_evkc syntactic_constraints canonical_context ty state coq_ctx.options in

        debug Pp.(fun () -> str"lp2term: evar: declared new: " ++
          Evar.print k ++ str" = " ++ str(F.Elpi.show elpi_evk));

        if List.length args <> Int.Map.cardinal canonical_context then
          CErrors.anomaly Pp.(str"Mismatch between canonical context and instance." ++ fnl () ++
            str"Instance:" ++ fnl () ++
            str (pp2string (P.term depth) t) ++ fnl () ++
            str"Canonical context:" ++ fnl () ++
            str(pp2string pp_cst relevant_constraint));
        let state, x, gls = aux ~depth state t in
        state, x, gl1 @ gls
      with Not_found ->

        debug Pp.(fun () -> str"lp2term: evar: unknown: calldepth:" ++ int calldepth ++ str " " ++ str(F.Elpi.show elpi_evk));

        match analyze_scope ~depth coq_ctx args with
        | `GoodToGo args_in_coq_ctx ->
           create_evar_unknown ~calldepth syntactic_constraints
             coq_ctx ~args_in_coq_ctx ~depth state elpi_evk ~on_ty (E.kool x)
        | `NeedsRestriction (is_deterministic, keep_mask)
          when is_deterministic || coq_ctx.options.hoas_holes = Some Heuristic ->

          debug Pp.(fun () -> str"evar: unknown: needs restriction ");

          let state, new_uv = F.Elpi.make state in
          let ass =
            let rec mk_restriction d acc = function
              | [] -> E.mkUnifVar new_uv ~args:(List.rev acc) state
              | true :: mask -> E.mkLam (mk_restriction (d+1) (E.mkBound d :: acc) mask)
              | false :: mask -> E.mkLam (mk_restriction (d+1) acc mask) in
            mk_restriction calldepth [] keep_mask in
          let restriction_assignment =
            let u = E.mkUnifVar elpi_evk ~args:[] state in
            debug Pp.(fun () ->
              str"evar: unknown: restriction assignment: "
              ++ str (pp2string (P.term calldepth) u)
              ++ str " = "
              ++ str (pp2string (P.term calldepth) ass));
            API.Conversion.Unify(u ,ass) in
          let args =
            CList.map_filter (fun (b,a) -> if b then Some a else None) (List.combine keep_mask args) in
          let state, t, gls = aux ~depth state (E.mkUnifVar new_uv ~args state) in
          state, t, restriction_assignment :: gls

        | `NeedsRestriction _ ->
           err Pp.(str "Flexible term outside pattern fragment:"++cut ()++str (pp2string (P.term depth) @@ E.kool x))
    end

  (* errors *)
  | E.Lam _ ->
       err Pp.(str "out of place lambda: "++
               str (pp2string P.(term depth) t))
  | _ -> err Pp.(str"Not a HOAS term:" ++ str (P.Debug.show_term t))

and lp2int ~depth ~ctx lp =
  match E.look ~depth lp with
  | E.CData n when CD.is_int n -> CD.to_int n
  | _ -> err Pp.(str"lp2constr: " ++ str ctx ++ str" not an int: " ++
                  str (P.Debug.show_term lp))

(* Evar info out of thin air: the user wrote an X that was never encountered by
   type checking (of) hence we craft a tower ?1 : ?2 : Type and link X with ?1 *)
and create_evar_unknown ~calldepth syntactic_constraints (coq_ctx : 'a conv_context) ~args_in_coq_ctx ~depth ~on_ty state elpi_evk orig =
  debug Pp.(fun () ->
      str"lp2term: evar: create_unknown: whole ctx:" ++
      Printer.pr_named_context_of coq_ctx.env (get_sigma state) ++ str" ; "++
      Printer.pr_rel_context_of coq_ctx.env (get_sigma state) );
  debug Pp.(fun () ->
      str"lp2term: evar: create_unknown: visible ctx:" ++
      str (pp2string (P.list (P.term depth) " ") (List.map E.mkBound args_in_coq_ctx)));

  let env = (restrict_conv_context args_in_coq_ctx state coq_ctx).env in

  debug Pp.(fun () ->
      str"lp2term: evar: create_unknown: restricted ctx:" ++
      Printer.pr_named_context_of coq_ctx.env (get_sigma state) ++
      Printer.pr_rel_context_of env (get_sigma state));

  let state, (k, kty) = S.update_return engine state (fun ({ sigma } as e) ->
    let sigma, (ty, _) = Evarutil.new_type_evar ~naming:(Namegen.IntroFresh (Names.Id.of_string "e")) env sigma Evd.univ_rigid in
    let ty_key, _ = EConstr.destEvar sigma ty in
    if on_ty then
      { e with sigma }, (ty_key, None)
    else
      let sigma, t = Evarutil.new_evar ~typeclass_candidate:false ~naming:(Namegen.IntroFresh (Names.Id.of_string "e")) env sigma ty in
      let t_key, _ = EConstr.destEvar sigma t in
      { e with sigma }, (t_key, Some ty_key)) in
  (*let state = S.update UVMap.uvmap state (UVMap.add elpi_evk k) in*)
  let state, gls_kty =
    match kty with
    | None -> state, []
    | Some k ->
        let state, _,_, gls = in_elpi_evar ~calldepth k state in
        state, gls in
  let state, gls_k = in_elpi_fresh_evar ~calldepth k ~raw_ev:elpi_evk elpi_evk state in
  debug Pp.(fun () ->
    str"lp2term: evar: create_unknown: new link: ? |> " ++
      Printer.pr_named_context_of env (get_sigma state) ++ str" |- ? = " ++ Evar.print k ++ cut() ++
      str(show_coq_engine @@ S.get engine state));
  let state, x, gls_orig = lp2constr ~calldepth syntactic_constraints coq_ctx ~depth state ~on_ty orig in
  state, x, gls_kty @ gls_k @ gls_orig

(* Evar info read back from a constraint (contains the context and the type) *)
and declare_evar_of_constraint ~calldepth elpi_revkc elpi_evkc syntactic_constraints ctx (depth_concl,concl) state options =
  let state, coq_ctx, gl1 =
    of_elpi_ctx ~calldepth syntactic_constraints depth_concl ctx state
      (empty_conv_context ~options state) in
  let state, ty, gl2 = lp2constr ~calldepth syntactic_constraints coq_ctx ~depth:depth_concl state concl in
  let state, k = S.update_return engine state (fun ({ sigma } as e) ->
    let sigma, t = Evarutil.new_evar~typeclass_candidate:false ~naming:(Namegen.IntroFresh (Names.Id.of_string "elpi_evar")) coq_ctx.env sigma ty in
    { e with sigma }, fst (EConstr.destEvar sigma t)) in
  let state = UVMap.add k elpi_revkc elpi_evkc state in
  debug Pp.(fun () ->
    str"lp2term: evar: new from constraint: " ++ int depth_concl ++ str" |> " ++
      pp_coq_ctx coq_ctx state ++ str" |- " ++
      str(pp2string (P.term depth_concl) concl) ++
      str " = " ++ Evar.print k ++ spc () ++ str (UVMap.show state));
  state, k, gl1 @ gl2
;;

let lp2constr syntactic_constraints coq_ctx ~depth state t =
  debug Pp.(fun () ->
      str"lp2term: depth=" ++ int depth ++
      str " ctx=[" ++ pp_coq_ctx coq_ctx state ++ str"]" ++
      str " term=" ++ str (pp2string (P.term depth) t));
  let state, t, gls = lp2constr ~calldepth:depth syntactic_constraints coq_ctx ~depth state t in
  debug Pp.(fun () ->
      str"lp2term: out=" ++
      (Printer.pr_econstr_env (get_global_env state) (get_sigma state) t) ++
      spc () ++ str "elpi2coq:" ++ cut () ++ str(UVMap.show state) ++ Termops.pr_evar_map None (Global.env()) (get_sigma state));
  state, t, gls

(* ********************************* }}} ********************************** *)

let set_sigma state sigma = S.update engine state (fun x -> { x with sigma })
let set_initial_sigma state sigma = S.update engine state (fun x -> assert(Evd.is_empty x.sigma); { x with sigma })

(* We reset the evar map since it depends on the env in which it was created *)
let grab_global_env ~uctx state =
  let env0 = get_global_env state in
  let env = Global.env () in
  if env == env0 then state
  else
    if Environ.universes env0 == Environ.universes env then
      let state = S.set engine state (CoqEngine_HOAS.from_env_sigma  env (get_sigma state)) in
      state  
    else
      let state = S.set engine state (CoqEngine_HOAS.from_env_keep_univ_and_sigma ~uctx ~env0 ~env (get_sigma state)) in
      state
let grab_global_env_drop_univs_and_sigma state =
  let env0 = get_global_env state in
  let env = Global.env () in
  if env == env0 then state
  else
    let state = S.set engine state (CoqEngine_HOAS.from_env_sigma env (Evd.from_env env)) in
    let state = UVMap.empty state in
    state

let grab_global_env_drop_sigma state =
  let env0 = get_global_env state in
  let env = Global.env () in
  if env == env0 then state
  else begin
    let sigma = get_sigma state in
    let ustate = Evd.ustate sigma in
    let state = S.set engine state (CoqEngine_HOAS.from_env_sigma env (Evd.from_ctx ustate)) in
    let state = UVMap.empty state in
    state
  end
    
let grab_global_env_drop_sigma_keep_univs ~uctx state =
  let env0 = get_global_env state in
  let env = Global.env () in
  if env == env0 then state
  else begin
    let sigma = get_sigma state in
    let state = S.set engine state (CoqEngine_HOAS.from_env_keep_univ_of_sigma ~uctx ~env0 ~env sigma) in
    let state = UVMap.empty state in
    state
  end
  
let solvec = E.Constants.declare_global_symbol "solve"
let msolvec = E.Constants.declare_global_symbol "msolve"
let goalc = E.Constants.declare_global_symbol "goal"
let nablac = E.Constants.declare_global_symbol "nabla"
let sealc = E.Constants.declare_global_symbol "seal"
let openc = E.Constants.declare_global_symbol "coq.ltac.open"
let allc = E.Constants.declare_global_symbol "coq.ltac.all"

(* the global symbols declared in coq-HOAS.elpi (but tac): predicates whose
   rules are in Elpi, and data constructors *)
let hoas_constants = [
  solvec; msolvec; declc; defc; declare_evc; rm_evarc; evarc;
  sortc; globalc; pglobalc; lamc; prodc; letc; appc; matchc; fixc; mfixc; locatedc;
  cofixc; mcofixc; primitivec; mfix_tyc; mfix_boc; mcofix_tyc; mcofix_boc;
  nablac; sealc; goalc; openc; allc ]

let mk_goal hyps rev ty ev args =
  E.mkApp goalc hyps [rev ;ty; ev; U.list_to_lp_list args]

let in_elpi_goal state ~args ~hyps ~raw_ev ~ty ~ev =
  mk_goal hyps raw_ev ty ev args

let show_coq_engine ?with_univs state =
  show_coq_engine ?with_univs (S.get engine state)
  
let show_coq_elpi_engine_mapping state =
  "Rocq-Elpi mapping:\n" ^ UVMap.show state

let show_all_engine state = show_coq_engine ~with_univs:true state ^ "\n" ^ show_coq_elpi_engine_mapping state

(* Section variables of [env] which are not section variables of some goal,
   since they were cleared, possibly replaced by a proof variable with the
   same name (e.g. [specialize (secvar x)]) *)
let hidden_section_vars_of_goal env sigma k =
  let all = Id.Set.of_list (section_ids env) in
  let EvarInfo info = Evd.find sigma k in
  let present = Id.Set.of_list (section_ids_of_named_context ~global_env:env (Evd.evar_filtered_hyps info)) in
  Id.Set.diff all present

(* The section variables cleared in a goal: they don't occur in the goal, or
   they were replaced by a proof variable with the same name *)
let cleared_section_vars_of_goal env sigma k =
  let all = Id.Set.of_list (section_ids env) in
  let EvarInfo info = Evd.find sigma k in
  Id.Set.diff all (section_decl_ids_of_named_context ~global_env:env (Evd.evar_filtered_hyps info))

let warn_cleared_section_vars =
  CWarnings.create ~name:"elpi.cleared-section-variables" ~category:elpi_cat
    Pp.(fun () -> strbrk "The goals do not agree on which section variables \
      are cleared, hence these section variables may appear in the goals \
      produced by the tactic.")

(* The section variables cleared in all the goals, if they agree *)
let common_cleared_section_vars env sigma = function
  | [] -> Some Id.Set.empty
  | g :: gs ->
      let cleared = cleared_section_vars_of_goal env sigma g in
      if List.for_all (fun g -> Id.Set.equal cleared (cleared_section_vars_of_goal env sigma g)) gs
      then Some cleared
      else None

let hidden_section_vars_of_goals env sigma goals =
  if common_cleared_section_vars env sigma goals = None then warn_cleared_section_vars ();
  List.fold_left (fun hidden g ->
    Id.Set.union hidden (hidden_section_vars_of_goal env sigma g)) Id.Set.empty goals

(* Goals can be produced mid-run (eg by coq.ltac.call) by tactics that clear
   section variables *)
let hide_cleared_section_vars state k =
  let hidden = hidden_section_vars_of_goal (get_global_env state) (get_sigma state) k in
  let current = S.get hidden_section_vars state in
  if Id.Set.subset hidden current then state
  else begin
    warn_cleared_section_vars ();
    S.set hidden_section_vars state (Id.Set.union hidden current)
  end

let sealed_goal2lp ~depth ~args ~in_elpi_tac_arg ~base state k =
  let calldepth = depth in
  let state = hide_cleared_section_vars state k in
  let env = get_section_env state in
  let sigma = get_sigma state in
  let state, elpi_goal_evar, elpi_raw_goal_evar, evar_decls = in_elpi_evar ~calldepth k state in
  let evar_concl, goal_ctx, _goal_env =
    info_of_undefined_evar ~env ~sigma k in
  let state, g, gls =
    under_coq2elpi_ctx ~calldepth state goal_ctx
      ~mk_ctx_item:(fun _ t -> E.mkApp nablac (E.mkLam t) [])
      (fun coq_ctx ~depth state ->
            let state, args, gls_args = API.Utils.map_acc (in_elpi_tac_arg ~base ~depth ?calldepth:(Some calldepth) coq_ctx [] sigma) state args in
            let args = List.flatten args in
            let state, hyps, raw_ev, ev, goal_ty, gls =
              in_elpi_evar_concl evar_concl ~raw_uvar:elpi_raw_goal_evar elpi_goal_evar
                coq_ctx ~calldepth ~depth state in
          state, E.mkApp sealc (in_elpi_goal state ~args ~hyps ~raw_ev ~ty:goal_ty ~ev) [], gls_args @ gls) in
  state, g, evar_decls @ gls

let sealed_solved_goal2lp ~depth state k =
  let calldepth = depth in
  let env = get_section_env state in
  let sigma = get_sigma state in
  let evar_body, evar_concl, goal_ctx, _goal_env =
    info_of_defined_evar ~env ~sigma k in
  let state, g, gls =
    under_coq2elpi_ctx ~calldepth state goal_ctx
      ~mk_ctx_item:(fun _ t -> E.mkApp nablac (E.mkLam t) [])
      (fun coq_ctx ~depth state ->
            let tate, hyps, evar_body, evar_concl, gls = in_elpi_solved_evar evar_body evar_concl coq_ctx ~calldepth ~depth state in
          state, E.mkApp sealc (in_elpi_goal state ~args:[] ~hyps ~raw_ev:evar_body ~ty:evar_concl ~ev:evar_body) [], gls) in
  state, g, gls

let solvegoal2query sigma goals loc args ~in_elpi_tac_arg ~depth:calldepth ~base state =

  let state = S.set engine state (from_env_sigma (get_global_env state) sigma) in
  let state = S.set hidden_section_vars state (hidden_section_vars_of_goals (get_global_env state) sigma goals) in

  debug Pp.(fun () -> str"initial coq sigma:\n" ++ str (show_all_engine state));
  debug Pp.(fun () -> str"initial coq goals:\n" ++ prlist_with_sep spc Evar.print goals);

  let state, gl, gls =
    API.Utils.map_acc (fun state goal ->
      if not (Evd.is_undefined sigma goal) then
        err Pp.(str (Printf.sprintf "Evar %d is not a goal" (Evar.repr goal)));

      sealed_goal2lp ~depth:calldepth ~in_elpi_tac_arg ~args ~base state goal) state goals in

  let state, ek = F.Elpi.make ~name:"NewGoals" state in
  let newgls = E.mkUnifVar ek ~args:[] state in

  let query =
    E.mkApp API.RawData.Constants.orc
      (E.mkApp msolvec (U.list_to_lp_list gl) [newgls])
      [E.mkApp allc (E.mkApp openc (E.mkConst solvec) []) [U.list_to_lp_list gl;newgls]] in

  state, query, gls
;;

let sealed_goal2lp ~depth state goal =
  sealed_goal2lp ~depth ~args:[] ~base:() ~in_elpi_tac_arg:(fun ~base ~depth ?calldepth _ _ _ _ _ -> assert false) state goal

let sealed_maybe_solved_goal2lp ~depth state k =
  let sigma = get_sigma state in
  if Evd.is_defined sigma k then sealed_solved_goal2lp ~depth state k
  else sealed_goal2lp ~depth state k 


(* type 'arg tactic_main = Solve of 'arg list | Custom of string *)

let solvegoals2query sigma goals loc ~main:args ~in_elpi_tac_arg ~depth ~base state =
  solvegoal2query sigma goals loc args ~in_elpi_tac_arg ~depth ~base state
    
let eat_n_lambdas ~depth t upto state =
  let open E in
  let rec aux n t =
    if n = upto then t
    else match look ~depth:n t with
      | Lam t -> aux (n+1) t
      | UnifVar(r,a) -> aux (n+1) (mkUnifVar r ~args:(a@[mkConst n]) state)
      | Const c -> aux (n+1) (mkApp c (mkConst n) [])
      | App (c, x, xs) -> aux (n+1) (mkApp c x (xs@[mkConst n]))
      | _ -> CErrors.anomaly Pp.(str "rocq-elpi eat_n_lambdas : " ++
        str(pp2string (P.term depth) t))
      in

    aux depth t

type declared_goal =
  | Open of { evar:Evar.t; scope: E.term list; ctx: E.term; args: E.term list}
  | Closed_by_side_effect
  | Not_a_goal

let get_goal_ref ~depth syntactic_constraints state t =
  match E.look ~depth t with
  | E.App(c,ctx,[_;_;g;i]) when c == goalc ->
     begin match E.look ~depth g with
     | E.UnifVar(ev,scope) ->
       begin try
         let uv = find_evar ev syntactic_constraints in
         let evar = UVMap.host_failsafe uv state in
         Open {ctx; evar; scope; args = U.lp_list_to_list ~depth i}
       with Not_found -> 
         Not_a_goal
       end
     | _ -> Closed_by_side_effect
     end
  | _ -> Not_a_goal
  
let uvar2evar ~depth syntactic_constraints state t =
  match E.look ~depth t with
  | E.UnifVar(ev,_) ->
     begin try
       let uv = find_evar ev (E.constraints syntactic_constraints) in
       Some (UVMap.host_failsafe uv state)
     with Not_found -> None
     end
  | _ -> None

let rec get_sealed_goal_ref ~depth syntactic_constraints state t =
  match E.look ~depth t with
  | E.App(c,g,[]) when c == nablac ->
     begin match E.look ~depth g with
     | E.Lam g -> get_sealed_goal_ref ~depth:(depth+1) syntactic_constraints state g
     | _ -> err Pp.(str"Not a lambda after nabla: " ++ str(pp2string (P.term depth) g))
     end
  | E.App(c,g,[]) when c == sealc ->
     get_goal_ref ~depth syntactic_constraints state g
  | _ -> Not_a_goal

let no_list_given = function
  | E.UnifVar _ -> true
  | _ -> false

let rec skip_lams ~depth d t = match E.look ~depth t with
  | E.Lam t -> skip_lams ~depth:(depth+1) (d+1) t
  | x -> x, d

let is_uvar ~depth t =
  match E.look ~depth t with
  | E.UnifVar(e,_) -> Some e
  | _ -> None

let elpi_solution_to_coq_solution ~eta_contract_solution ~calldepth syntactic_constraints state =
  let { sigma; global_env } as e = S.get engine state in
  
  debug Pp.(fun () -> str"elpi sigma -> coq sigma: before:\n" ++ str (show_all_engine state));

  (* if ?X <-> Y   =  Z, we have two cases:
     - Z unknown  ---> we update the link, i.e. ?X <-> Z (no update, the code below does it)
     - ?B <-> Z   ---> we propagate the unif to Coq, i.e. ?X = ?B
  *)
  let updates =
    UVMap.fold (fun k er e elpi_solution updates ->
      match elpi_solution with
      | None -> updates
      | Some t ->
          match is_uvar ~depth:0 t with
          | None -> updates
          | Some e' when UVMap.mem_elpi e' state && not @@ Evar.equal k (UVMap.host_failsafe e' state) -> updates
          | Some e' -> (k,er,e') :: updates
    ) state [] in
  let state = List.fold_left (fun state (k,r,e) ->
    let state = UVMap.remove_host k state in
    UVMap.add k r e state
    ) state updates in

  debug Pp.(fun () -> str"elpi sigma -> coq sigma: synchronized:\n" ++ str (show_all_engine state));

  let state, assigned, changed, extra_gls =
    UVMap.fold (fun k _ _ elpi_solution (state, assigned, changed, extra) ->
      match elpi_solution with
      | None -> (state, assigned, changed, extra)
      | Some t ->

       (* The canonical context in which have to port the solution found by elpi *)
       let _, ctx, _ = info_of_undefined_evar ~env:(get_section_env state) ~sigma k in

       (* under_coq_ctx is tied to elpi terms, while here I need the coq_ctx to
          convert the term back, hence this spill hack *)
       let spilled_solution = ref (EConstr.mkProp) in
       let eta_reduced = ref false in
       let state, _, gls = under_coq2elpi_ctx ~calldepth:0 state ctx ~mk_ctx_item:(fun _ x -> x) 
         (fun coq_ctx ~depth state ->
           debug Pp.(fun () ->
               str"solution for "++ Evar.print k ++ str" in ctx=" ++ cut () ++
               Printer.pr_named_context_of coq_ctx.env (get_sigma state) ++ cut () ++
               str" at depth=" ++ int depth ++ str" id term=" ++ str(pp2string (P.term 0) t));

           (* These meta-level-lambdas are elpi specific, they don't exist in Coq *)
           debug Pp.(fun () -> str "before:" ++ str(pp2string (P.term 0) t));
           let t = eat_n_lambdas ~depth:0 t coq_ctx.proof_len state in
           debug Pp.(fun () -> str "after:" ++ str(pp2string (P.term coq_ctx.proof_len) t)); 

           let state, solution, gls = lp2constr
               syntactic_constraints coq_ctx ~depth state t in

            let solution =
              if eta_contract_solution then
                let sol' = eta_contract coq_ctx.env (get_sigma state) solution in
                eta_reduced := sol' != solution;
                sol'
              else solution in

            let gls = gls |> List.map (function
              | DeclareEvar(k,d,r,s) -> DeclareEvar(k,calldepth,r,s)
              | x -> x
            ) in

           spilled_solution := solution;
           state, E.mkNil (* dummy *), gls)
       in
       let coq_solution = !spilled_solution in

       let state = S.update engine state (fun ({ sigma } as e) ->
          let sigma = 
            if !eta_reduced then
              let info = Evd.find_undefined sigma k in
              let ty = Evd.evar_concl info  in 
              Typing.check (Evd.evar_env global_env info) sigma coq_solution ty 
            else sigma in
          let sigma = Evd.define k coq_solution sigma in
          { e with sigma }) in

       (* since the order in which we add is not topological*)
       let assigned = Evar.Set.add k assigned in

       state, assigned, true, gls :: extra) state
     (state, Evar.Set.empty, false, [])
  in
    
  (* Drop from the mapping the evars that were assigned *)
  let state = UVMap.filter_host (fun k -> not (Evar.Set.mem k assigned)) state in

  debug Pp.(fun () -> str"elpi sigma -> coq sigma: after:\n" ++ str (show_all_engine state));

  state, assigned, changed, List.(concat (rev extra_gls))
  

let sealed_goals2ev ~depth constraints state pp_ctx r =
  let syntactic_constraints = E.constraints constraints in
  let l, depth = skip_lams ~depth 0 (r) in
  if no_list_given l then None
  else
    let l = U.lp_list_to_list ~depth (E.kool l) in
    let declared = CList.filter_map (fun x ->
      match get_sealed_goal_ref ~depth syntactic_constraints state x with
      | Open {evar; _} -> Some evar
      | Closed_by_side_effect -> None 
      | Not_a_goal -> 
        err Pp.(str"Not a goal " ++ str(pp2string (P.term depth) x) ++ str " in " ++ cut () ++
          str(pp2string (API.Pp.constraints pp_ctx) constraints))) l in
    Some declared

let rec reachable1 sigma root acc =
  let EvarInfo info = Evd.find sigma root in
  let res =
    match Evd.evar_body info with
    | Evd.Evar_empty -> Evar.Set.add root acc
    | Evd.Evar_defined d -> acc in
  let res = Evar.Set.union res @@ Evarutil.filtered_undefined_evars_of_evar_info sigma info in
  if Evar.Set.equal res acc then acc else reachable sigma res res
and reachable sigma roots acc =
  Evar.Set.fold (reachable1 sigma) roots acc

let reachable sigma roots acc =
  let res = reachable sigma roots acc in
  debug Pp.(fun () ->
      str"reachable from:" ++
      prlist_with_sep spc Evar.print (Evar.Set.elements roots) ++
      str" = " ++
      prlist_with_sep spc Evar.print (Evar.Set.elements res));
  res

let sealed_goals2coqgoals all_goals constraints state assignments pp_ctx =
   match API.Data.StrMap.find "NewGoals" assignments with
   | exception Not_found -> Evar.Set.elements all_goals , []
   | r ->
      match sealed_goals2ev ~depth:0 constraints state pp_ctx r with
      | None -> Evar.Set.elements all_goals, []
      | Some declared -> declared, Evar.Set.elements @@ Evar.Set.diff all_goals (List.fold_right Evar.Set.add declared Evar.Set.empty)

let solution2evd ~eta_contract_solution sigma0 { API.Data.constraints; assignments; state; pp_ctx } roots =
  let state, solved_goals, _, _gls = elpi_solution_to_coq_solution ~eta_contract_solution ~calldepth:0 constraints state in
  let sigma = get_sigma state in
  let reachable_undefined_evars = reachable sigma roots Evar.Set.empty in
  let declared_goals, shelved_goals =
    sealed_goals2coqgoals (Evar.Set.diff reachable_undefined_evars solved_goals) constraints state assignments pp_ctx in
  let reachable_undefined_evars =
    List.fold_left (fun e x -> Evar.Set.add x e) reachable_undefined_evars (declared_goals @ shelved_goals) in
  debug Pp.(fun () -> str "Goals: " ++ prlist_with_sep spc Evar.print declared_goals);
  debug Pp.(fun () -> str "Shelved Goals: " ++ prlist_with_sep spc Evar.print shelved_goals);
  Evd.fold_undefined (fun k _ sigma ->
    if Evar.Set.mem k reachable_undefined_evars || Evd.mem sigma0 k then sigma
    else Evd.remove sigma k
    ) sigma sigma,
  declared_goals,
  shelved_goals

(* Clear the section variables in [cleared], unless something (still)
   depends on them. Clearing goes by name, but a proof variable may have the
   name of a cleared section variable, hence we only consider section
   variables. *)
let tclCLEAR_SECTION_VARS cleared =
  Proofview.Goal.enter (fun gl ->
    let env = Proofview.Goal.env gl in
    let section = section_decl_ids_of_named_context ~global_env:(Global.env ()) (Environ.named_context_val env) in
    let to_clear = Id.Set.inter cleared section in
    if Id.Set.is_empty to_clear then Proofview.tclUNIT ()
    else
      (* innermost first, so that a cleared variable does not prevent
         clearing the ones it depends on *)
      Proofview.Goal.hyps gl |> List.filter_map (fun d ->
        let id = Context.Named.Declaration.get_id d in
        if Id.Set.mem id to_clear then Some id else None) |>
      List.map (fun id -> Tacticals.tclTRY (Tactics.clear [id])) |>
      Tacticals.tclTHENLIST)

let tclSOLUTION2EVD ~eta_contract_solution sigma0 solution gls =
  let open Proofview.Unsafe in
  let open Tacticals in
  let open Proofview.Notations in
  tclGETSHELF >>= fun sh ->
    let roots = List.fold_right Evar.Set.add gls Evar.Set.empty in
    let sigma, declared_goals, shelved_goals = solution2evd ~eta_contract_solution sigma0 solution roots in

    let future_goals, sigma = Evd.pop_future_goals sigma in
    let future_goals = Evd.FutureGoals.map_filter (Proofview.Unsafe.advance sigma) future_goals in
    (* The evars Rocq creates while the tactic runs are future goals, also the
       ones that are declared or shelved: here we only want the other ones *)
    let already_handled = Evar.Set.of_list (Evd.shelf sigma @ shelved_goals @ declared_goals) in
    let future_goals = Evd.FutureGoals.filter (fun ev -> not @@ Evar.Set.mem ev already_handled) future_goals in
    let goals = Evd.FutureGoals.comb future_goals @ declared_goals in
    let sigma = Proofview.Unsafe.mark_as_goals sigma goals in
    let comb = CList.map (fun x -> Proofview.with_empty_state x) goals in

    (* The section variables cleared in the input goals stay cleared in the
       output goals (when the input goals agree on them) *)
    let clear_section_vars =
      match common_cleared_section_vars (Global.env ()) sigma0 gls with
      | Some cleared when not (Id.Set.is_empty cleared) -> tclCLEAR_SECTION_VARS cleared
      | _ -> Proofview.tclUNIT () in

  tclTHENLIST [
    tclEVARS sigma;
    tclSETGOALS @@ comb;
    tclNEWSHELVED shelved_goals;
    clear_section_vars;
  ]


let set_current_sigma ~depth state sigma =

  debug Pp.(fun () -> str"bringing updated sigma back to lp");

  let state = set_sigma state sigma in
  let state, assignments, decls, to_remove_coq, to_remove_elpi =
    UVMap.fold (fun k elpi_raw_evk elpi_evk solution (state, assignments, decls, to_remove_coq, to_remove_elpi as acc) ->
      let EvarInfo info = Evd.find sigma k in
      match Evd.evar_body info with
      | Evd.Evar_empty -> acc
      | Evd.Evar_defined c ->
          let env = get_section_env state in
          let ctx = proof_context_of_evar_info ~global_env:env ~filtered_hyps:(Evd.evar_filtered_hyps info) in
          let assigned = E.mkUnifVar elpi_evk ~args:[] state in
          debug Pp.(fun () ->
              str"set_current_sigma: preparing assignment for " ++ str (pp2string (P.term depth) assigned) ++
              str" under context " ++ Printer.pr_named_context env sigma (EConstr.Unsafe.to_named_context ctx));
          let state, t, dec = under_coq2elpi_ctx ~mk_ctx_item:(fun _ -> E.mkLam) ~calldepth:depth state ctx (fun coq_ctx ~depth:new_ctx_depth state ->
            constr2lp coq_ctx ~calldepth:depth ~depth:new_ctx_depth state c) in
          let assignment = API.Conversion.Unify(assigned, t) in
          debug Pp.(fun () ->
            str"set_current_sigma: assignment at depth" ++ int depth ++
            str" is: " ++ str (pp2string (P.term depth) assigned) ++
            str" = " ++ str (pp2string (P.term depth) t));
          state, assignment :: assignments, dec :: decls, k :: to_remove_coq, (elpi_raw_evk, elpi_evk, List.length ctx) :: to_remove_elpi
      ) state (state,[],[],[],[]) in
  let state = List.fold_right UVMap.remove_host to_remove_coq state in
  let removals = List.map2 (fun (rk,k,ano) e ->
    let args = CList.init ano (fun x -> E.mkConst (x+depth)) in
    let raw_ev = E.mkUnifVar rk ~args state in
    let ev = E.mkUnifVar k ~args state in
    RmEvar (e,raw_ev, ev)) to_remove_elpi to_remove_coq in
  state, removals @ List.concat decls @ assignments

(* elpi -> Entries.mutual_inductive_entry **************************** *)

(* documentation of the Coq API

  Coq < Inductive foo (A : Type) (a : A) : A -> Prop := K : foo A a a.

  {Entries.mind_entry_record = None; mind_entry_finite = Finite;
   mind_entry_params =
    [(a, Entries.LocalAssumEntry _UNBOUND_REL_1);
     (A, Entries.LocalAssumEntry Type@{Top.1})];
   mind_entry_inds =
    [{Entries.mind_entry_typename = foo;
      mind_entry_arity = _UNBOUND_REL_2 -> Prop; mind_entry_template = false;
      mind_entry_consnames = [K];
      mind_entry_lc =
       [_UNBOUND_REL_3 _UNBOUND_REL_2 _UNBOUND_REL_1 _UNBOUND_REL_1]}];
   mind_entry_universes = Entries.Monomorphic_ind_entry Top.1 |= ;
   mind_entry_private = None}

  Coq < Inductive bar (n m : nat) : Prop := K (_ : bar n (S m)).

  {Entries.mind_entry_record = None; mind_entry_finite = Finite;
   mind_entry_params =
    [(m, Entries.LocalAssumEntry nat); (n, Entries.LocalAssumEntry nat)];
   mind_entry_inds =
    [{Entries.mind_entry_typename = bar; mind_entry_arity = Prop;
      mind_entry_template = false; mind_entry_consnames = [K];
      mind_entry_lc =
       [_UNBOUND_REL_3 _UNBOUND_REL_2 (S _UNBOUND_REL_1) ->
        _UNBOUND_REL_4 _UNBOUND_REL_3 _UNBOUND_REL_2]}];
   mind_entry_universes = Entries.Monomorphic_ind_entry ;
   mind_entry_private = None}
*)

type coercion_status = Regular | Off | Reversible
type record_field_att =
  | Coercion of coercion_status
  | Canonical of bool

let coercion_status = let open API.Conversion in let open API.AlgebraicData in declare {
  ty = TyName "coercion-status";
  doc = "Status of a record field w.r.t. coercions";
  pp = (fun fmt _ -> Format.fprintf fmt "<todo>");
  constructors = [
    K("regular","",N,
        B Regular,
        M (fun ~ok ~ko -> function Regular -> ok | _ -> ko ()));
    K("reversible","",N,
        B Reversible,
        M (fun ~ok ~ko -> function Reversible -> ok | _ -> ko ()));
    K("off","",N,
      B Off,
      M (fun ~ok ~ko -> function Off -> ok | _ -> ko ()));
  ]
} |> API.ContextualConversion.(!<)
  
let record_field_att = let open API.Conversion in let open API.AlgebraicData in let open Elpi.Builtin in declare {
  ty = TyName "field-attribute";
  doc = "Attributes for a record field. Can be left unspecified, see defaults below.";
  pp = (fun fmt _ -> Format.fprintf fmt "<todo>");
  constructors = [
    K("coercion","default off",A(coercion_status,N),
        B (fun x -> Coercion (x)),
        M (fun ~ok ~ko -> function Coercion x -> ok (x) | _ -> ko ()));
    K("canonical","default true, if field is named",A(bool,N),
        B (fun x -> Canonical(x)),
        M (fun ~ok ~ko -> function Canonical x -> ok (x) | _ -> ko ()));  
  ]
} |> API.ContextualConversion.(!<)

let record_field_attributes = Elpi.Builtin.unspec (API.BuiltInData.list record_field_att)

let is_coercion_att = function
  | Elpi.Builtin.Unspec -> Off
  | Elpi.Builtin.Given l ->
      let rec aux = function
      | [] -> Off
      | Coercion x :: _ -> x
      | _ :: l -> aux l
      in
        aux l
let is_canonical_att = function
  | Elpi.Builtin.Unspec -> true
  | Elpi.Builtin.Given l ->
      let rec aux = function
      | [] -> true
      | Canonical x :: _ -> x
      | _ :: l -> aux l
      in
        aux l

let implicit_kind : Glob_term.binding_kind API.Conversion.t = let open API.Conversion in let open API.AlgebraicData in let open Glob_term in declare {
  ty = TyName "implicit_kind";
  doc = "Implicit status of an argument";
  pp = (fun fmt -> function
    | NonMaxImplicit -> Format.fprintf fmt "implicit"
    | Explicit -> Format.fprintf fmt "explicit"
    | MaxImplicit -> Format.fprintf fmt "maximal");
  constructors = [
    K("implicit","regular implicit argument, eg Arguments foo [x]",N,
      B NonMaxImplicit,
      M (fun ~ok ~ko -> function NonMaxImplicit -> ok | _ -> ko ()));
    K("maximal","maximally inserted implicit argument, eg Arguments foo {x}",N,
      B MaxImplicit,
      M (fun ~ok ~ko -> function MaxImplicit -> ok | _ -> ko ()));
    K("explicit","explicit argument, eg Arguments foo x",N,
      B Explicit,
      M (fun ~ok ~ko -> function Explicit -> ok | _ -> ko ()));
  ]
} |> API.ContextualConversion.(!<)

let in_coq_imp ~depth st x =
  let open Elpi.Builtin in
  match (unspec implicit_kind).API.Conversion.readback ~depth st x with
  | st, Unspec, gl  -> assert(gl = []); st, Glob_term.Explicit
  | st, Given x, gl -> assert(gl = []); st, x

let in_elpi_imp ~depth st x =
  let st, x, gl = implicit_kind.API.Conversion.embed ~depth st x in
  assert (gl = []);
  st, x

let arity_parameterc = E.Constants.declare_global_symbol ~variant:"rocq.1" "parameter"
let inductive_parameterc = E.Constants.declare_global_symbol ~variant:"rocq.2" "parameter"
let arityc = E.Constants.declare_global_symbol "arity"
let constructorc = E.Constants.declare_global_symbol "constructor"
let inductivec = E.Constants.declare_global_symbol "inductive"
let minductivec = E.Constants.declare_global_symbol "minductive"
let mblockc = E.Constants.declare_global_symbol "mblock"
let recordc = E.Constants.declare_global_symbol "record"
let fieldc = E.Constants.declare_global_symbol "field"
let end_recordc = E.Constants.declare_global_symbol "end-record"

let in_elpi_id = function
  | Names.Name.Name id -> CD.of_string (Names.Id.to_string id)
  | Names.Name.Anonymous -> CD.of_string "_"

let in_elpi_bool state b =
  let _, b, _ = Elpi.Builtin.bool.API.Conversion.embed ~depth:0 state b in
  b
let in_coq_bool ~depth state ~default b =
  let _, b, _ = Elpi.Builtin.(unspec bool).API.Conversion.readback ~depth state b in
  match b with
  | Elpi.Builtin.Given b -> b
  | Elpi.Builtin.Unspec -> default

let in_elpi_arity_parameter id ~imp ty rest =
  E.mkApp arity_parameterc (in_elpi_id @@ Context.binder_name id) [imp;ty;E.mkLam rest]
let in_elpi_inductive_parameter id ~imp ty rest =
  E.mkApp inductive_parameterc (in_elpi_id @@ Context.binder_name id) [imp;ty;E.mkLam rest]
  
let in_elpi_arity t =
  E.mkApp arityc t []

let in_elpi_indtdecl_record rid arity kid rest =
  E.mkApp recordc (in_elpi_id rid) [arity;in_elpi_id kid;rest]
let in_elpi_indtdecl_endrecord () =
  E.mkConst end_recordc

let in_elpi_field atts n ty fields =
  E.mkApp fieldc atts [in_elpi_id n; ty; E.mkLam fields]

let in_elpi_indtdecl_inductive state find id arity constructors =
  let coind = not (Declarations.CoFinite = find) in
  E.mkApp inductivec (in_elpi_id id) [in_elpi_bool state coind; arity;E.mkLam @@ U.list_to_lp_list constructors]

let in_elpi_indtdecl_minductive state find id arity rest =
  let coind = not (Declarations.CoFinite = find) in
  E.mkApp minductivec (in_elpi_id id) [in_elpi_bool state coind; arity;E.mkLam rest]

let in_elpi_indtdecl_mblock constructor_blocks =
  let constructor_blocks = List.map U.list_to_lp_list constructor_blocks in
  E.mkApp mblockc (U.list_to_lp_list constructor_blocks) []

let in_elpi_indtdecl_constructor id ty =
  E.mkApp constructorc (in_elpi_id id) [ty]

type record_field_spec = { name : Name.t; is_coercion : coercion_status; is_canonical : bool }
let in_elpi_indtdecl_field ~depth s { name; is_coercion; is_canonical } ty rest =
  let open API.Conversion in
  let s, att, gl = record_field_attributes.embed ~depth s (Elpi.Builtin.Given [Coercion is_coercion; Canonical is_canonical]) in
  assert(gl = []);
  s, E.mkApp fieldc att [in_elpi_id name;ty;E.mkLam rest]

let force_name =
  let n = ref 0 in
  function
  | Name.Name x -> x
  | _ ->
     incr n; Id.of_string (Printf.sprintf "_missing_parameter_name_%d_" !n)

let force_name_ctx =
  let open Context in
  let open Rel.Declaration in
  List.map (function
    | LocalAssum(n,t) -> LocalAssum (map_annot (fun n -> Name (force_name n)) n, t)
    | LocalDef(n,b,ty) -> LocalDef(map_annot (fun n -> Name (force_name n)) n, b, ty))
;;

(* The kernel checks the relevance mark carried by a binder against the sort of
   the binder's type, so a term assembled by hand -- rather than obtained from
   elaboration -- can be rejected on a mark alone.  Retyping recovers the right
   mark, but it is partial on open terms: when it gives up we keep the mark that
   was already there rather than guess. *)
let retyped_relevance env sigma ~dflt ty =
  try Retyping.relevance_of_type env sigma ty
  with Retyping.RetypeError _ -> dflt

let relevance_of_binder env sigma na ty =
  { na with Context.binder_relevance =
      retyped_relevance env sigma ~dflt:na.Context.binder_relevance ty }

(* Same, for every binder of a term.  Only the marks a node's own binders carry
   are fixed here; the descent, and the environment each subterm is retyped in,
   are [Termops.map_constr_with_full_binders]'.  That is what makes [Case], [Fix]
   and [CoFix] safe: their bodies are not closed, and retyping them in the
   ambient context would not fail, it would silently mark the wrong types. *)
let retype_relevance_of_binders env sigma t =
  let open Context.Rel.Declaration in
  (* A rel_context is innermost-first, the [name] arrays of a [Case] run the
     other way; [decls] below is the context reversed to match. *)
  let rec fix_telescope env acc decls nas =
    match decls, nas with
    | [], [] -> env, Array.of_list (List.rev acc)
    | d :: decls, na :: nas ->
        let na = relevance_of_binder env sigma na (get_type d) in
        fix_telescope (EConstr.push_rel (set_annot na d) env) (na :: acc) decls nas
    | _ -> assert false (* annotate_case returns a context per bound name *)
  in
  let fix_binders env t =
    match EConstr.kind sigma t with
    | Constr.Prod(na,ty,bo) ->
        EConstr.mkProd(relevance_of_binder env sigma na ty,ty,bo)
    | Constr.Lambda(na,ty,bo) ->
        EConstr.mkLambda(relevance_of_binder env sigma na ty,ty,bo)
    | Constr.LetIn(na,v,ty,bo) ->
        EConstr.mkLetIn(relevance_of_binder env sigma na ty,v,ty,bo)
    | Constr.Fix(ri,(nas,tys,bos)) ->
        EConstr.mkFix(ri,(Array.map2 (relevance_of_binder env sigma) nas tys,tys,bos))
    | Constr.CoFix(i,(nas,tys,bos)) ->
        EConstr.mkCoFix(i,(Array.map2 (relevance_of_binder env sigma) nas tys,tys,bos))
    | Constr.Case(ci,u,pms,((rnas,rbo),rrel),iv,c,bs) ->
        (* The names of the return clause and of the branches bind the
           inductive's indices and the constructors' arguments; their types are
           not in the node, they have to be recovered from the inductive. *)
        let _, _, _, ((rctx,_),_), _, _, abs =
          EConstr.annotate_case env sigma (ci,u,pms,((rnas,rbo),rrel),iv,c,bs) in
        let renv, rnas = fix_telescope env [] (List.rev rctx) (Array.to_list rnas) in
        let bs = Array.map2 (fun (ctx,_) (nas,bo) ->
            snd (fix_telescope env [] (List.rev ctx) (Array.to_list nas)), bo) abs bs in
        EConstr.mkCase(ci,u,pms,
          ((rnas,rbo),retyped_relevance renv sigma ~dflt:rrel rbo),iv,c,bs)
    | _ -> t
  in
  (* The marks have to be fixed before the descent, not after: the binders a
     node is rebuilt with are the ones the map found there. *)
  let rec aux env t =
    Termops.map_constr_with_full_binders env sigma EConstr.push_rel aux env
      (fix_binders env t) in
    aux env t

let readback_arity ~depth coq_ctx constraints state t =
  let lp2constr coq_ctx ~depth state t =
    lp2constr constraints coq_ctx ~depth state t in
  let rec aux_arity coq_ctx ~depth params impls state extra t =
    match E.look ~depth t with
    | E.App(c,name,[imp;ty;decl]) when is_coq_name ~depth name && c == arity_parameterc ->
        let state, name, gl0 = in_coq_annot ~depth state name in
        let state, imp = in_coq_imp ~depth state imp in
        let state, ty, gls = lp2constr coq_ctx ~depth state ty in
        let e = Context.Rel.Declaration.LocalAssum(name,ty) in
        aux_lam e coq_ctx ~depth (e :: params) (manual_implicit_of_binding_kind (Context.binder_name name) imp :: impls) state (gl0 :: gls :: extra) decl
    | E.App(c,ty,[]) when c == arityc ->
        let state, ty, gls = lp2constr coq_ctx ~depth state ty in
        state, params, impls, ty,  List.flatten @@ gls :: extra
    | _ -> err Pp.(str"arity expected, got: "++ str (pp2string P.(term depth) t))
  and aux_lam e coq_ctx ~depth params impls state extra t =
    match E.look ~depth t with
    | E.Lam t -> aux_arity (push_coq_ctx_local depth e coq_ctx) ~depth:(depth+1) params impls state extra t
    | _ -> err Pp.(str"lambda expected: "  ++
                  str (pp2string P.(term depth) t))
  in
    aux_arity coq_ctx ~depth [] [] state [] t
;;


let inference_nonuniform_params_off =
  CWarnings.create
    ~name:"elpi.unsupported-nonuniform-parameters-inference"
    ~category:Rocq_elpi_utils.elpi_cat Pp.(fun () ->
      strbrk"Inference of non-uniform parameters is not available in Elpi, please use the explicit | mark in the inductive declaration or Set Uniform Inductive Parameters")
[%%if coq = "9.0" || coq = "9.1" || coq = "9.2"]
let collapse = UState.collapse_sort_variables
[%%else]
let collapse = UState.collapse_sort_variables ~only_above_prop:false
[%%endif]
let restricted_sigma_of s state =
  let sigma = get_sigma state in
  let ustate = Evd.ustate sigma in
  let ustate = UState.restrict_even_binders ustate s in
  let ustate = UState.fix_undefined_variables ustate in
  let ustate = collapse ustate in
  let sigma = Evd.set_universe_context sigma ustate in
  sigma

let universes_of_term state t =
  let sigma = get_sigma state in
  snd (EConstr.universes_of_constr sigma t)

let universes_of_udecl state udecl =
  let used1, csts = dest_udecl udecl in
  let used2 = List.map (fun (x,_,y) -> [x;y]) (univ_csts_to_list csts) in
  let used = List.fold_right Univ.Level.Set.add used1 Univ.Level.Set.empty in
  let used = List.fold_right Univ.Level.Set.add (List.flatten used2) used in
  used

let name_universe_level = ref 0

let name_universe_level state l =
  S.update_return engine state (fun e ->
    let ustate = Evd.ustate e.sigma in
    match UState.id_of_level ustate l with
    | Some id -> e, id
    | None ->
        incr name_universe_level;
        let id = Id.of_string Printf.(sprintf "eu%d" !name_universe_level) in
        let ustate = UState.name_level l id ustate in
        let sigma = Evd.set_universe_context e.sigma ustate in
        { e with sigma }, id
  )


let poly_cumul_udecl_variance_of_options state options =
  match options.universe_decl with
  | NotUniversePolymorphic -> state, false, false, default_univ_decl, [| |]
  | Cumulative ((univ_lvlt_var,univdecl_extensible_instance),(univdecl_constraints,univdecl_extensible_constraints)) ->
    let univdecl_instance, variance = List.split univ_lvlt_var in
    state, true, true,
    mk_universe_decl univdecl_extensible_instance univdecl_extensible_constraints univdecl_constraints univdecl_instance,
    Array.of_list variance
  | NonCumulative((univ_lvlt,univdecl_extensible_instance),(univdecl_constraints,univdecl_extensible_constraints)) ->
    let univdecl_instance = univ_lvlt in
    let variance = List.init (List.length univdecl_instance) (fun _ -> None) in
    state, true, false,
    mk_universe_decl univdecl_extensible_instance univdecl_extensible_constraints univdecl_constraints univdecl_instance,
    Array.of_list variance

[%%if coq = "9.0"]
let comInductive_interp_mutual_inductive_constr ~cumulative ~poly ~template ~finite ~indnames =
  let flags = {
    ComInductive.poly;
    cumulative;
    template = Some false;
    finite;
    mode = None;
  }
  in
  let arities_explicit = List.map (fun _ -> true) indnames in
  let template_syntax = List.map (fun _ -> ComInductive.SyntaxAllowsTemplatePoly) indnames in
  ComInductive.interp_mutual_inductive_constr ~indnames ~arities_explicit ~template_syntax ~flags
[%%elif coq = "9.1"]
let comInductive_interp_mutual_inductive_constr ~cumulative ~poly ~template ~finite ~ctx_params ~env_ar_params ~indnames =
  let flags = {
    ComInductive.poly;
    cumulative;
    template = Some false;
    finite;
    mode = None;
  }
  in
  let arities_explicit = List.map (fun _ -> true) indnames in
  let template_syntax = List.map (fun _ -> ComInductive.SyntaxAllowsTemplatePoly) indnames in
  let env_ar = Environ.pop_rel_context (List.length ctx_params) env_ar_params in
  ComInductive.interp_mutual_inductive_constr ~indnames ~arities_explicit ~template_syntax ~flags ~env_ar ~ctx_params
[%%else]
let comInductive_interp_mutual_inductive_constr ~cumulative ~poly ~template ~finite ~ctx_params ~env_ar_params ~indnames =
  let flags = {
    ComInductive.poly = PolyFlags.make ~univ_poly:poly ~cumulative ~collapse_sort_variables:true;
    template = Some false;
    finite;
    mode = None;
    schemes = Default;
  }
  in
  let arities_explicit = List.map (fun _ -> true) indnames in
  let template_syntax = List.map (fun _ -> ComInductive.SyntaxAllowsTemplatePoly) indnames in
  let env_ar = Environ.pop_rel_context (List.length ctx_params) env_ar_params in
  ComInductive.interp_mutual_inductive_constr ~indnames ~arities_explicit ~template_syntax ~flags ~env_ar ~ctx_params
[%%endif]


let comInductive_interp_mutual_inductive_constr_post x = x

let lp2inductive_entry ~depth coq_ctx constraints state t =

  let lp2constr coq_ctx ~depth state t =
    lp2constr constraints coq_ctx ~depth state t in

  let check_consistency_and_drop_nuparams sigma nuparams name params arity =
    let eq_param ind_index x y =
      Name.equal
        (Context.Rel.Declaration.get_name x)
        (Context.Rel.Declaration.get_name y) &&
      EConstr.eq_constr_nounivs sigma
       (EConstr.Vars.liftn 1 ind_index (Context.Rel.Declaration.get_type x))
       (Context.Rel.Declaration.get_type y) in
    let rec aux n nuparams params =
      match nuparams, params with
      | [], params -> EC.it_mkProd_or_LetIn arity (List.rev params)
      | x :: nuparams, y :: params when eq_param n x y ->
          aux (succ n) nuparams params
      | x :: _, p ->  err Pp.(pr_nth n ++ str" non uniform parameter, named " ++
                              Name.print (Context.Rel.Declaration.get_name x) ++
                              str ", not found in constructor "++Id.print name)
    in aux 1 (List.rev nuparams) (List.rev params) in

  let aux_construtors coq_ctx ~depth (params,impls) (nuparams,nuimpls) arity itname finiteness state ks =

    let params = force_name_ctx params in
    let paramno = List.length params in

    (* decode constructors' types *)
    let (state, gls_rev), names_ktypes =
      CList.fold_left_map (fun (state, extra) t ->

        match E.look ~depth t with
        | E.App(c,name,[ty]) when c == constructorc ->
            begin match E.look ~depth name with
            | E.CData name when CD.is_string name ->
              let name = Id.of_string (CD.to_string name) in
              let state, params, impls, ty, gls = readback_arity ~depth coq_ctx constraints state ty in
              (state, gls :: extra), (name, ty, params, List.rev impls)
            | _ -> err Pp.(str"@gref expected: "  ++
                 str (pp2string P.(term depth) name))
            end
        | _ -> err Pp.(str"constructor expected: "  ++
                 str (pp2string P.(term depth) t)))
      (state,[]) ks in
    let knames, ktypes, kparams, kimpls = CList.split4 names_ktypes in

    let sigma = get_sigma state in

    (* Handling of non-uniform parameters *)
    let nupno = List.length nuparams in
    let ktypes = CList.map3 (check_consistency_and_drop_nuparams sigma nuparams) knames kparams ktypes in
    let kimpls = List.map (fun x -> impls @ x) kimpls in

    (* Relocation to match Coq's API.
     * From
     *  Params, Ind, NuParams |- ktys
     * To
     *  Ind, Params, NuParams |- ktys
     * This latter context is called, later, env_ar_params
     *)
    let ktypes = ktypes |> List.map (fun t ->
      let subst = CList.init (nupno + paramno + 1) (fun i ->
        if i < nupno then EC.mkRel (i+1)
        else if i = nupno then
          let ind = EC.mkRel (nupno + paramno + 1) in
          if paramno = 0 then ind
          else
            let ps =
              CArray.init paramno (fun i -> EC.mkRel (nupno + paramno - i)) in
            EC.mkApp (ind,ps)
        else EC.mkRel i) in
      EC.Vars.substl subst t
    ) in

    let state, (melims, mind, ubinders, uctx) =
      let private_ind = false in
      let state, poly, cumulative, udecl, variances =
        poly_cumul_udecl_variance_of_options state coq_ctx.options in
      let state, name = mk_coq_name state itname in
      let the_type =
        let open Context.Rel.Declaration in
        LocalAssum(name, EConstr.it_mkProd_or_LetIn arity (nuparams @ params)) in
      let env_ar_params = (Global.env ()) |> EC.push_rel the_type |> EC.push_rel_context (nuparams @ params) in

    (* restruction to used universes *)
    let state = minimize_universes state in
    let used =
      List.fold_left (fun acc t ->
          Univ.Level.Set.union acc
            (universes_of_term state t))
        (universes_of_term state arity) ktypes in
    let used =
      let open Context.Rel.Declaration in
      List.fold_left (fun acc -> function
        | (LocalDef(_,t,b)) ->
          Univ.Level.Set.union acc
           (Univ.Level.Set.union
            (universes_of_term state t)
            (universes_of_term state b))
        | (LocalAssum(_,t)) ->
          Univ.Level.Set.union acc
            (universes_of_term state t))
        used (nuparams @ params) in
      let sigma = restricted_sigma_of used state in

      state, comInductive_interp_mutual_inductive_constr
        ~sigma
        ~template:(Some false)
        ~udecl
        ~variances
        ~ctx_params:(nuparams @ params)
        ~arities:[arity]
        ~constructors:[knames, ktypes]
        ~env_ar_params
        ~cumulative
        ~poly
        ~private_ind
        ~finite:finiteness
        ~indnames:[itname] |> comInductive_interp_mutual_inductive_constr_post
      in
    let mind = { mind with
      Entries.mind_entry_record =
        if finiteness = Declarations.BiFinite then
          if coq_ctx.options.primitive = Some true then Some (Some [|Names.Id.of_string "record"|]) (* primitive record *)
          else Some None (* regular record *)
        else None } (* not a record *) in
    let i_impls = impls @ nuimpls in

    state, melims, mind, uctx, ubinders, i_impls, kimpls, List.(concat (rev gls_rev))
  in

  let rec aux_fields depth state ind fields =
    match E.look ~depth fields with
    | E.App(c,atts,[n; ty; fields]) when c == fieldc ->
      begin match E.look ~depth fields with
      | E.Lam fields ->
        let state, fs, tf, gl = aux_fields (depth+1) state ind fields in
        let state, name, gl0 = in_coq_name ~depth state n in
        let state, atts, gl1 = record_field_attributes.API.Conversion.readback ~depth state atts in
        state, { name = name.Context.binder_name; is_coercion = is_coercion_att atts; is_canonical = is_canonical_att atts } :: fs,
          in_elpi_prod name ty tf, gl0 :: gl1 :: gl
      | _ -> err Pp.(str"field/end-record expected: "++
                   str (pp2string P.(term depth) fields))
      end
    | E.Const c when c == end_recordc -> state, [], ind, []
    | _ ->  err Pp.(str"field/end-record expected: "++ 
                 str (pp2string P.(term depth) fields))
  in

  let constructor_blocks_of_lp ~depth blocks =
    U.lp_list_to_list ~depth blocks |>
    List.map (fun block -> U.lp_list_to_list ~depth block)
  in

  let relocate_mutual_constructor_type ~paramsno ~ninds t =
    let subst = CList.init (paramsno + ninds) (fun i ->
      let rel = i + 1 in
      if rel <= ninds then
        let ind = EC.mkRel (paramsno + rel) in
        if paramsno = 0 then ind
        else
          let ps = CArray.init paramsno (fun i -> EC.mkRel (paramsno - i)) in
          EC.mkApp (ind, ps)
      else EC.mkRel (rel - ninds)) in
    EC.Vars.substl subst t
  in

  (* The arity of the i-th member of a mutual block is read back in a context
     already extended with the binders of the i preceding members (see
     aux_mind_lam), hence its parameters live at de Bruijn i+1..i+paramsno.
     Arities cannot mention the inductive types being defined, so we drop these
     i binders and bring the parameters back to 1..paramsno, which is what
     it_mkProd_or_LetIn expects below. *)
  let relocate_mutual_arity sigma ~name ~nindsbefore t =
    if nindsbefore = 0 then t
    else if not (EConstr.Vars.noccur_between sigma 1 nindsbefore t) then
      err Pp.(str"minductive: the arity of " ++ Id.print name ++
              str" mentions an inductive type of the same block")
    else EConstr.Vars.liftn (-nindsbefore) (nindsbefore + 1) t
  in

  let aux_mutual_constructors coq_ctx ~depth (params,impls) inds state constructor_blocks =
    let params = force_name_ctx params in
    let paramsno = List.length params in
    let ninds = List.length inds in
    if List.length constructor_blocks <> ninds then
      err Pp.(str"mblock: expected " ++ int ninds ++ str" constructor blocks, got " ++
              int (List.length constructor_blocks));
    let state, constructor_infos, gls_rev =
      List.fold_left2 (fun (state, infos, gls_acc) (name, nuparams, nuimpls, arity, _kind) ks ->
        if nuparams <> [] then nYI "non-uniform parameters in mutual inductives";
        let (state, gls_rev), names_ktypes_impls =
          CList.fold_left_map (fun (state, extra) t ->
            match E.look ~depth t with
            | E.App(c,kname,[ty]) when c == constructorc ->
                begin match E.look ~depth kname with
                | E.CData kname when CD.is_string kname ->
                  let kname = Id.of_string (CD.to_string kname) in
                  let state, kparams, kimpls, ty, gls = readback_arity ~depth coq_ctx constraints state ty in
                  let ty = check_consistency_and_drop_nuparams (get_sigma state) nuparams kname kparams ty in
                  let ty = relocate_mutual_constructor_type ~paramsno ~ninds ty in
                  (state, gls :: extra), (kname, ty, impls @ (List.rev nuimpls) @ kimpls)
                | _ -> err Pp.(str"@gref expected: " ++ str (pp2string P.(term depth) kname))
                end
            | _ -> err Pp.(str"constructor expected: " ++ str (pp2string P.(term depth) t)))
          (state,[]) ks in
        let knames, ktypes, kimpls = CList.split3 names_ktypes_impls in
        state, (name, arity, knames, ktypes, impls @ List.rev nuimpls, kimpls) :: infos, gls_rev @ gls_acc)
      (state, [], []) inds constructor_blocks in
    let constructor_infos = List.rev constructor_infos in
    let indnames = List.map (fun (name, _, _, _, _, _) -> name) constructor_infos in
    let arities =
      List.mapi (fun i (name, arity, _, _, _, _) ->
        relocate_mutual_arity (get_sigma state) ~name ~nindsbefore:i arity)
        constructor_infos in
    let constructors = List.map (fun (_, _, knames, ktypes, _, _) -> knames, ktypes) constructor_infos in
    let ind_impls = List.map (fun (_, _, _, _, i_impls, k_impls) -> i_impls, k_impls) constructor_infos in
    let finiteness =
      match inds with
      | [] -> err Pp.(str"mblock: empty mutual inductive block")
      | (_, _, _, _, kind) :: rest ->
          if List.for_all (fun (_, _, _, _, kind') -> kind = kind') rest then kind
          else err Pp.(str"mblock: cannot mix inductive and coinductive declarations") in
    let state, (melims, mind, ubinders, uctx) =
      let private_ind = false in
      let state, poly, cumulative, udecl, variances =
        poly_cumul_udecl_variance_of_options state coq_ctx.options in
      let ind_types =
        List.mapi (fun i (name, arity) ->
          let ty = EConstr.it_mkProd_or_LetIn arity params in
          Context.Rel.Declaration.LocalAssum(EConstr.nameR name, EConstr.Vars.lift i ty))
          (List.combine indnames arities) in
      let env_ar_params =
        let env_ar = List.fold_left (fun env ind_type -> EC.push_rel ind_type env) (Global.env ()) ind_types in
        EC.push_rel_context params env_ar in
      let state = minimize_universes state in
      let used =
        List.fold_left (fun acc t ->
          Univ.Level.Set.union acc (universes_of_term state t))
          Univ.Level.Set.empty arities in
      let used =
        List.fold_left (fun acc (_, ktypes) ->
          List.fold_left (fun acc t -> Univ.Level.Set.union acc (universes_of_term state t)) acc ktypes)
          used constructors in
      let used =
        let open Context.Rel.Declaration in
        List.fold_left (fun acc -> function
          | LocalDef(_,t,b) ->
              Univ.Level.Set.union acc
                (Univ.Level.Set.union (universes_of_term state t) (universes_of_term state b))
          | LocalAssum(_,t) -> Univ.Level.Set.union acc (universes_of_term state t))
          used params in
      let sigma = restricted_sigma_of used state in
      state, comInductive_interp_mutual_inductive_constr
        ~sigma
        ~template:(Some false)
        ~udecl
        ~variances
        ~ctx_params:params
        ~arities
        ~constructors
        ~env_ar_params
        ~cumulative
        ~poly
        ~private_ind
        ~finite:finiteness
        ~indnames |> comInductive_interp_mutual_inductive_constr_post
    in
    state, (melims, mind, uctx, ubinders, None, ind_impls), List.concat (List.rev gls_rev)
  in


  let rec aux_decl coq_ctx ~depth params impls state extra t =

    match E.look ~depth t with
    | E.App(c,name,[imp;ty;decl]) when is_coq_name ~depth name && c == inductive_parameterc ->
        let state, name, gl0 = in_coq_annot ~depth state name in
        let state, imp = in_coq_imp ~depth state imp in
        let state, ty, gls = lp2constr coq_ctx ~depth state ty in
        let e = Context.Rel.Declaration.LocalAssum(name,ty) in
        aux_lam e coq_ctx ~depth (e :: params) (manual_implicit_of_binding_kind (Context.binder_name name) imp :: impls) state (gls :: extra) decl
    | E.App(c,id,[fin;arity;rest])
      when c == minductivec ->
        let  state, e, fin, iname, nuparams, nuimpls, arity, gl1 =
          aux_inductive ~depth id fin arity coq_ctx state in
        aux_mind_lam e coq_ctx ~depth params impls [(iname, nuparams, List.rev nuimpls, arity, fin)] state (gl1 :: extra) rest
    | E.App(c,id,[fin;arity;ks])
      when c == inductivec ->
        let  state, e, fin, iname, nuparams, nuimpls, arity, gl1 =
          aux_inductive ~depth id fin arity coq_ctx state in
        aux_ind_lam e coq_ctx ~depth params impls state ks nuparams nuimpls arity iname fin (gl1 :: extra)
    | E.App(c,id,[arity;kn;fields]) when c == recordc ->
      begin match E.look ~depth kn with
      | E.CData kname when CD.is_string kname ->

        let state, arity, gl1 = lp2constr coq_ctx ~depth state arity in

        let state, name, gl2 = in_coq_annot ~depth state id in
        if Name.is_anonymous (Context.binder_name name) then
          err Pp.(str"id expected, got: "++ str (pp2string P.(term depth) id));
        let e = Context.Rel.Declaration.LocalAssum(name,arity) in
        let iname =
          match Context.binder_name name with Name x -> x | _ -> assert false in
        let fields = U.move ~from:depth ~to_:(depth+1) fields in
        (* We simulate the missing binders for the inductive *)
        let ind = E.mkConst depth in
        let state, fields_names_coercions, kty, gl3 = aux_fields (depth+1) state ind fields in
        let k = [E.mkApp constructorc kn [in_elpi_arity kty]] in
        let state, melims, idecl, uctx, ubinders, i_impls, ks_impls, gl4 =
          aux_construtors (push_coq_ctx_local depth e coq_ctx) ~depth:(depth+1) (params,List.rev impls) ([],[]) arity iname Declarations.BiFinite
            state k in
        let primitive = coq_ctx.options.primitive = Some true in
        state, (melims, idecl, uctx, ubinders, Some (primitive,fields_names_coercions), [i_impls, ks_impls]), List.(concat (rev (gl2 :: gl1 :: extra)))
      | _ -> err Pp.(str"id expected, got: "++
                 str (pp2string P.(term depth) kn))
      end
    | _ -> err Pp.(str"(co)inductive/record expected: "++
                 str (pp2string P.(term depth) t))
  and aux_lam e coq_ctx ~depth params impls state extra t =
    match E.look ~depth t with
    | E.Lam t -> aux_decl (push_coq_ctx_local depth e coq_ctx) ~depth:(depth+1) params impls state extra t
    | _ -> err Pp.(str"lambda expected: "  ++
                 str (pp2string P.(term depth) t))
  and aux_inductive ~depth id fin arity coq_ctx state =
    let state, name, gl0 = in_coq_annot ~depth state id in
    if Name.is_anonymous (Context.binder_name name) then
      err Pp.(str"id expected, got: "++ str (pp2string P.(term depth) id));
    let fin = if in_coq_bool ~depth state ~default:true fin then Declarations.Finite else Declarations.CoFinite in
    let state, nuparams, nuimpls, arity, gl1 = readback_arity ~depth coq_ctx constraints state arity in
    let e = Context.Rel.Declaration.LocalAssum(name,arity) in
    let iname =
      match Context.binder_name name with Name x -> x | _ -> assert false in
    state, e, fin, iname, nuparams, nuimpls, arity, gl0 @ gl1

  and aux_mind_decl coq_ctx ~depth params impls inds state extra t =
    match E.look ~depth t with
    | E.App(c,id,[fin;arity;rest]) when c == minductivec ->
        let  state, e, fin, iname, nuparams, nuimpls, arity, gl1 =
          aux_inductive ~depth id fin arity coq_ctx state in
        aux_mind_lam e coq_ctx ~depth params impls ((iname, nuparams, List.rev nuimpls, arity, fin) :: inds) state (gl1 :: extra) rest
    | E.App(c,blocks,[]) when c == mblockc ->
        let inds = List.rev inds in
        let constructor_blocks = constructor_blocks_of_lp ~depth blocks in
        let state, res, gl2 = aux_mutual_constructors coq_ctx ~depth (params,List.rev impls) inds state constructor_blocks in
        state, res, List.(concat (rev (gl2 :: extra)))
    | _ -> err Pp.(str"minductive/mblock expected: " ++ str (pp2string P.(term depth) t))
  and aux_ind_lam e coq_ctx ~depth params impls state ks nuparams nuimpls arity iname fin extra =
    match E.look ~depth ks with
    | E.Lam t ->
        let ks = U.lp_list_to_list ~depth:(depth+1) t in
        let state, melims, idecl, uctx, ubinders, i_impls, ks_impls, gl2 =
          aux_construtors (push_coq_ctx_local depth e coq_ctx) ~depth:(depth+1) (params,List.rev impls) (nuparams, List.rev nuimpls) arity iname fin
            state ks in
        state, (melims, idecl, uctx, ubinders, None, [i_impls, ks_impls]), List.(concat (rev (gl2 :: extra)))
    | _ -> err Pp.(str"lambda expected: "  ++
              str (pp2string P.(term depth) ks))
      
  and aux_mind_lam e coq_ctx ~depth params impls inds state extra t =
    match E.look ~depth t with
    | E.Lam t -> aux_mind_decl (push_coq_ctx_local depth e coq_ctx) ~depth:(depth+1) params impls inds state extra t
    | _ -> err Pp.(str"lambda expected: " ++ str (pp2string P.(term depth) t))
  in
  aux_decl coq_ctx ~depth [] [] state [] t
;;

let rec safe_combine3 l1 l2 l3 ~default3 =
  match l1, l2, l3 with
  | [], [], [] -> []
  | x::xs, y::ys, z::zs -> (x,y,z) :: safe_combine3 xs ys zs ~default3
  | x::xs, y::ys, [] -> (x,y,default3) :: safe_combine3 xs ys [] ~default3
  | _ -> raise (Invalid_argument "safe_combine3")

let rec safe_combine2_impls l1 l2 ~default2 =
  match l1, l2 with
  | [], _ -> []
  | x::xs, y::ys -> (x,y) :: safe_combine2_impls xs ys ~default2
  | x::xs, [] -> (x,default2) :: safe_combine2_impls xs [] ~default2
let safe_combine2_impls l1 l2 ~default2 =
  let l = safe_combine2_impls (List.rev l1) l2 ~default2 in
  List.rev l


(* convention: nuparams are also in each constructor *)
type 'a ctx_entry = { id : Id.t; typ : EConstr.t; extra : 'a }
type constructor = { id : Id.t; arity : Glob_term.binding_kind ctx_entry list; typ : EConstr.t }
type inductive_decl = {
  id : Id.t;
  nuparams : Glob_term.binding_kind ctx_entry list;
  typ : EConstr.t;
  constructors : constructor list;
  kind : Declarations.recursivity_kind;
}
type record_decl = {
  id : Id.t;
  kid : Id.t;
  typ : EConstr.t;
  fields : record_field_att list ctx_entry list;
}
type ind_decl =
  | Inductive of inductive_decl
  | Record of record_decl
  | Mutual of inductive_decl list
type hoas_ind = {
  params : Glob_term.binding_kind ctx_entry list;
  decl : ind_decl;
}

let mk_inductive_parameter2 ~depth name impl ty rest state =
  let state, imp = in_elpi_imp ~depth state impl in
  state, in_elpi_inductive_parameter ~imp name ty rest
let mk_arity_parameter2 ~depth name impl ty rest state =
  let state, imp = in_elpi_imp ~depth state impl in
  state, in_elpi_arity_parameter ~imp name ty rest
  
let mk_ctx_item_record_field ~depth name atts ty rest state =
  let state, atts, gls = record_field_attributes.API.Conversion.embed ~depth state (Elpi.Builtin.Given atts) in
  state, in_elpi_field atts (Context.binder_name name) ty rest

let under_coq2elpi_relctx ~calldepth state (ctx : 'a ctx_entry list) ~coq_ctx ~mk_ctx_item kont =
  let gls = ref [] in
  let rec aux ~depth coq_ctx hyps state = function
    | [] ->
        let state, t, gls_t = kont coq_ctx hyps ~depth state in
        gls := gls_t @ !gls;
        state, t
    | { id; typ; extra } :: rest ->
        let state, name = mk_coq_name state id in
        let state, ty, gls_ty = constr2lp coq_ctx ~calldepth ~depth state typ in
        gls := gls_ty @ !gls;
        let hyp = mk_decl ~depth name ~ty in
        let hyps = { E.hsrc = hyp ; hdepth = depth } :: hyps in
        let e = Context.Rel.Declaration.LocalAssum (name, typ) in
        let coq_ctx = push_coq_ctx_local depth e coq_ctx in
        let state, rest = aux ~depth:(depth+1) coq_ctx hyps state rest in
        mk_ctx_item ~depth name extra ty rest state
  in
    let state, t = aux ~depth:calldepth coq_ctx [] state (List.rev ctx) in
    state, t, !gls
;;

[%%if coq = "9.0" || coq = "9.1"]
let inst_opt_names inst_opt = inst_opt
[%%else]
let inst_opt_names inst_opt = Option.map EConstr.EInstance.make inst_opt
[%%endif]

let type_of_global state r inst_opt = API.State.update_return engine state (fun x ->
  let names = inst_opt_names inst_opt in
  let sigma, c = Evd.fresh_global x.global_env x.sigma r ?names in
  let ty = Retyping.get_type_of x.global_env sigma c in
  { x with sigma }, (ty, EConstr.Unsafe.to_instance @@ snd @@ EConstr.destRef sigma c))


let compute_with_uinstance ~depth options state f x inst_opt =
  match options.uinstance with
  | NoInstance ->
    let state, r, i = f state x inst_opt in
    state, r, i, []
  | ConcreteInstance i ->
    let state, r, i = f state x (Option.append inst_opt (Some i)) in
    state, r, i, []
  | VarInstance (v_head, v_args, v_depth) ->
    let state, r, i = f state x inst_opt in
    match i with
    | None -> state, r, None, []
    | Some uinst ->
      let v' = U.move ~from:v_depth ~to_:depth (E.mkUnifVar v_head ~args:v_args state) in
      let state, lp_uinst, extra_goals = uinstance.API.Conversion.embed ~depth state uinst in
      state, r, Some uinst, API.Conversion.Unify (v', lp_uinst) :: extra_goals
    

let embed_arity ~depth coq_ctx state (relctx,ty) =
  let calldepth = depth in
  under_coq2elpi_relctx ~calldepth ~coq_ctx state relctx
    ~mk_ctx_item:mk_arity_parameter2
    (fun coq_ctx hyps ~depth state ->
        let state, ty, gl = constr2lp coq_ctx ~calldepth ~depth state ty in
        state, in_elpi_arity ty, gl)
;;
    

let hoas_ind2lp ~depth coq_ctx state { params; decl } =
  let calldepth = depth in
  under_coq2elpi_relctx ~calldepth ~coq_ctx state params
    ~mk_ctx_item:mk_inductive_parameter2
    (fun coq_ctx hyps ~depth state -> match decl with
   | Inductive _
   | Mutual _ ->
      let inds =
        match decl with
        | Mutual l -> l | Inductive x -> [x] | Record _ -> assert false in
      let ninds = List.length inds in
      let sigma = get_sigma state in
      let paramsno = List.length params in
     (* Relocation to match Coq's API.
      * From
      *  Ind, Params, NuParams |- ktys
      * To
      *  Params, Ind, NuParams |- ktys
      *)
      let rec iter n acc f =
        if n = 0 then acc
        else iter (n-1) (f acc) f in
      let subst arityno = CList.init (arityno + paramsno + ninds) (fun i ->
        let i = i + 1 in
        if i <= arityno then EC.mkRel i
        else if i <= arityno + paramsno then EC.mkRel (i + ninds)
        else
          let indno = i - arityno - paramsno in
          let ind = EC.mkRel (arityno + indno) in
          iter paramsno ind (fun x -> EConstr.mkLambda (EConstr.anonR,EConstr.mkProp,EConstr.Vars.lift 1 x))) in
      let reloc ctx_len t =
        let t = EC.Vars.substl (subst ctx_len) t in
        Reductionops.nf_beta (Global.env()) sigma t in
      (* Arities are stated in the context of the parameters only, while the
         embedding of the n-th member of a mutual block takes place in a
         coq_ctx already extended with the binders of the n preceding members.
         We hence lift the arity telescope over these n binders. *)
      let lift_arity_over_inds n ((nuparams : Glob_term.binding_kind ctx_entry list),typ) =
        if n = 0 then (nuparams,typ)
        else
          let len = List.length nuparams in
          List.mapi (fun i (x : Glob_term.binding_kind ctx_entry) ->
            { x with typ = EC.Vars.liftn n (len - i) x.typ }) nuparams,
          EC.Vars.liftn n (len + 1) typ in
      let rec embed_arities coq_ctx depth state nindsbefore = function
        | [] -> state, [], coq_ctx, depth, []
        | { id; nuparams; typ; _ } :: rest ->
            let nuparams, typ = lift_arity_over_inds nindsbefore (nuparams,typ) in
            let state, arity, gls = embed_arity ~depth coq_ctx state (nuparams,typ) in
            let coq_ctx = push_coq_ctx_local depth (Context.Rel.Declaration.LocalAssum(EConstr.anonR,EConstr.mkProp)) coq_ctx in
            let state, arities, coq_ctx, depth, gls_rest = embed_arities coq_ctx (depth+1) state (nindsbefore+1) rest in
            state, arity :: arities, coq_ctx, depth, gls @ gls_rest in
      let state, arities, coq_ctx, depth, gls1 = embed_arities coq_ctx depth state 0 inds in
      let embed_constructor state { id; arity; typ } =
        let alen = List.length arity in
        let kctx = List.mapi (fun i ({ extra; typ } as x) -> { x with typ = reloc (alen - i -1) typ }) arity in
        let state, karity, gl = embed_arity ~depth coq_ctx state (kctx,reloc alen typ) in
        state, in_elpi_indtdecl_constructor (Name id) karity, gl in
      begin match decl with
      | Record _ -> assert false
      | Mutual _ ->
          let embed_constructor_block state { constructors; _ } =
            API.Utils.map_acc embed_constructor state constructors in
          let state, constructor_blocks, gls2 =
            API.Utils.map_acc embed_constructor_block state inds in
          let body = in_elpi_indtdecl_mblock constructor_blocks in
          let body =
            List.fold_right2 (fun { id; kind; _ } arity body ->
              in_elpi_indtdecl_minductive state kind (Name id) arity body)
              inds arities body in
          state, body, List.flatten [gls1; gls2]
      | Inductive { constructors; id; kind } ->
          let state, ks, gls2 =
            API.Utils.map_acc embed_constructor state constructors in
          state, in_elpi_indtdecl_inductive state kind (Name id) (List.hd arities) ks, List.flatten [gls1 ; gls2]
      end
   | Record { id; kid; typ; fields } ->
      let embed_record_constructor state fields =
        under_coq2elpi_relctx ~calldepth:depth state fields
          ~coq_ctx
          ~mk_ctx_item:mk_ctx_item_record_field
            (fun coq_ctx hyps ~depth state -> state, in_elpi_indtdecl_endrecord (), [])
      in
      let state, sort, gls1 = constr2lp coq_ctx ~calldepth ~depth state typ in
      let state, rd, gls2 = embed_record_constructor state fields in
      state, in_elpi_indtdecl_record (Name id) sort (Name kid) rd, gls1 @ gls2
    )
;;

let param2ctx l =
  let open Context.Rel.Declaration in
  List.map (function
  | LocalAssum( { Context.binder_name = Anonymous },typ), (Glob_term.Explicit as bk) -> { id = Id.of_string "_"; typ; extra = bk }
  | LocalAssum( { Context.binder_name = Name id },typ), bk -> { id; typ; extra = bk }
  | LocalDef _, _ -> nYI "let-in in inductive parameters"
  | _ -> assert false) l

let nonexpimpls impls =
  let rec aux = function
    | [] -> []
    | Glob_term.Explicit :: l -> aux l
    | l -> l in
    aux (List.rev impls)

let drop_nparams_from_ctx n ctx =
  let ctx, _ = CList.chop (List.length ctx - n) ctx in
  ctx

let ideclc = E.Constants.declare_global_symbol "indt-decl"
let uideclc = E.Constants.declare_global_symbol "upoly-indt-decl"

(* the global symbols of this file declared in coq-arg-HOAS.elpi *)
let arg_hoas_constants = [
  get_optionc; ideclc; uideclc;
  arity_parameterc; inductive_parameterc; arityc; constructorc; inductivec;
  minductivec; mblockc; recordc; fieldc; end_recordc ]


[%%if coq = "9.0" || coq = "9.1"]
let mind_record (mib,_) = mib.Declarations.mind_record
[%%else]
let mind_record (_,mip) = mip.Declarations.mind_record
[%%endif]

[%%if coq = "9.0" || coq = "9.1"]
let find_structure env ind = Structures.Structure.find ind
[%%else]
let find_structure env ind = Structures.Structure.find env ind
[%%endif]


[%%if coq = "9.0" || coq = "9.1" || coq = "9.2"]
let get_template_instance mind uinst = uinst
[%%else]
let get_template_instance mind uinst = match mind.Declarations.mind_template with
| None -> uinst
| Some templ -> templ.template_defaults
[%%endif]

let inductive_decl2lp ~depth coq_ctx constraints state (mutind,uinst,mind,(i_impls,k_impls)) =
  let { Declarations.mind_params_ctxt;
        mind_finite = kind;
        mind_nparams = allparamsno;
        mind_nparams_rec = paramsno;
      } = mind in
  let t_uinst = get_template_instance mind uinst in
  let ntyps = Array.length mind.mind_packets in
  let mind_params_ctxt = Vars.subst_instance_context t_uinst mind_params_ctxt in
  let allparams = List.map EConstr.of_rel_decl mind_params_ctxt in
  let i_impls0 = match i_impls with [] -> [] | x :: _ -> x in
  let allparams = safe_combine2_impls allparams i_impls0 ~default2:Glob_term.Explicit |> param2ctx in
  let nuparamsno = allparamsno - paramsno in
  let nuparams, params = CList.chop nuparamsno allparams in

  let sigma = get_sigma state in
  let drop_nparams_from_term n x =
    let x = EConstr.of_constr x in
    let ctx, sort = EConstr.decompose_prod_decls sigma x in
    let ctx = drop_nparams_from_ctx n ctx in
    EConstr.it_mkProd_or_LetIn sort ctx in
  let one_inductive_decl ind_index ind _i_impls k_impls =
    let { Declarations.mind_consnames = constructor_names;
          mind_typename = id;
          mind_nf_lc = constructor_types;
        } = ind in
    let mind_record = mind_record (mind,ind) in
    let constructor_types =
      constructor_types |> Array.map (fun (ctx,ty) ->
        Vars.subst_instance_context t_uinst ctx, Vars.subst_instance_constr t_uinst ty) in
    let arity_w_params = Inductive.type_of_inductive ((mind,ind),uinst) in
    if mind_record = Declarations.NotRecord then
      let typ = drop_nparams_from_term allparamsno arity_w_params in
      let constructor_names = Array.to_list constructor_names in
      let constructor_types = Array.to_list constructor_types in
      if List.length constructor_names <> List.length constructor_types ||
         List.length k_impls > List.length constructor_names then
        err Pp.(str"ill-shaped mutual inductive constructor metadata for " ++ Id.print id ++
                str": names=" ++ int (List.length constructor_names) ++
                str" types=" ++ int (List.length constructor_types) ++
                str" implicits=" ++ int (List.length k_impls));
      let constructors =
        safe_combine3 constructor_names constructor_types k_impls ~default3:[] |>
        List.map (fun (id,(ctx,x),impls) ->
          let x =
            Term.it_mkProd_or_LetIn x ctx |>
            Inductive.abstract_constructor_type_relatively_to_inductive_types_context ntyps mutind in
          let nonexpimplsno = List.length (nonexpimpls impls) in
          let ctx, typ = Term.decompose_prod_n_decls (max allparamsno nonexpimplsno) x in
          let ctx = EConstr.of_rel_context ctx in
          let typ = EConstr.of_constr typ in
          let ctx = safe_combine2_impls ctx impls ~default2:Glob_term.Explicit in
          let arity = drop_nparams_from_ctx paramsno ctx |> param2ctx in
          { id; arity; typ }) in
      Inductive { nuparams; id; typ; kind; constructors }
    else begin
      if ntyps <> 1 then nYI "mutual records";
      let kid = constructor_names.(0) in
      if (nuparamsno != 0) then nYI "record with non uniform paramters";
      let env = get_global_env state in
      let projections = (find_structure env (mutind,ind_index)).Structures.Structure.projections in
      let fieldsno = List.length projections in
      let kctx, _ = constructor_types.(0) in
      let kctx = EConstr.of_rel_context kctx in
      let kctx = drop_nparams_from_ctx paramsno kctx in
      if (List.length kctx != fieldsno) then CErrors.anomaly Pp.(str"record fields number != projections");
      let typ = drop_nparams_from_term allparamsno arity_w_params in
      let open Structures.Structure in
      let fields_atts = List.map (fun { proj_name; proj_body; proj_canonical; } ->
        proj_name,
          (match proj_body with
            | None -> Coercion Off
            | Some c ->
               try
                  let { Coercionops.coe_reversible } = Coercionops.coercion_info (Names.GlobRef.ConstRef c) in
                  Coercion (if coe_reversible then Reversible else Regular)
               with Not_found -> Coercion Off) ::
          (Canonical proj_canonical) :: [])
        (List.rev projections) in
      let param2field l =
        let open Context.Rel.Declaration in
        List.map (function
        | LocalAssum( { Context.binder_name = Anonymous },typ), (Anonymous,atts) -> { id = Id.of_string "_"; typ; extra = atts }
        | LocalAssum( { Context.binder_name = Name id },typ), (Name id1,atts) when Id.equal id id1 -> { id; typ; extra = atts }
        | LocalAssum _, _ -> CErrors.anomaly Pp.(str"record fields names != projections");
        | LocalDef _, _ -> nYI "let-in in record fields parameters") l in
      let fields = List.combine kctx fields_atts |> param2field in
      Record { id; kid; typ; fields }
    end
  in
  let packets = Array.to_list mind.mind_packets in
  let rec pad_impls xs ys default =
    match xs, ys with
    | [], _ -> []
    | _ :: xs, y :: ys -> y :: pad_impls xs ys default
    | _ :: xs, [] -> default :: pad_impls xs [] default in
  let i_impls = pad_impls packets i_impls [] in
  let k_impls = pad_impls packets k_impls [] in
  let decls = List.mapi (fun i ind ->
    let i_impls_i = List.nth i_impls i in
    let k_impls_i = List.nth k_impls i in
    one_inductive_decl i ind i_impls_i k_impls_i) packets in
  let decl = match decls with
    | [decl] -> decl
    | decls ->
        Mutual (List.map (function Inductive d -> d | Record _ -> nYI "mutual records" | Mutual _ -> assert false) decls) in
  let ind = { params; decl } in
  hoas_ind2lp ~depth coq_ctx state ind
;;
[%%if coq = "9.0" || coq = "9.1" || coq = "9.2" || coq = "9.3"]
let ucontext_of_mind_entry _ubinders mie =
  let open Entries in
  match mie.mind_entry_universes with
  | Template_ind_entry _ -> nYI "template polymorphic inductives"
  | Polymorphic_ind_entry uc -> Some uc
  | Monomorphic_ind_entry -> None

let unabstract_mind_entry _ubinders mie = mie
[%%else]
let ucontext_of_mind_entry ubinders mie =
  let open Entries in
  match mie.mind_entry_universes with
  | Template_ind_entry _ -> nYI "template polymorphic inductives"
  | Monomorphic_ind_entry -> None
  | Polymorphic_ind_entry _ ->
    begin match fst ubinders with
    | UState.Polymorphic_entry uc -> Some uc
    | UState.Monomorphic_entry _ ->
        CErrors.anomaly Pp.(str"universe polymorphic inductive entry with monomorphic universes")
    end

let unabstract_mind_entry ubinders mie =
  let open Entries in
  match ucontext_of_mind_entry ubinders mie with
  | None -> mie
  | Some uc ->
    let inst = UVars.UContext.instance uc in
    let one_ind ind = { ind with
      mind_entry_arity = Vars.subst_instance_constr inst ind.mind_entry_arity;
      mind_entry_lc = List.map (Vars.subst_instance_constr inst) ind.mind_entry_lc } in
    { mie with
      mind_entry_params = Vars.subst_instance_context inst mie.mind_entry_params;
      mind_entry_inds = List.map one_ind mie.mind_entry_inds }
[%%endif]

let upoly_decl_of ~depth state ~loose_udecl mie upoly =
  let open Entries in
  match upoly with
  | None -> state, (fun i -> E.mkApp ideclc i []), []
  | Some uc ->
    let qvars, vars = UVars.Instance.to_array @@ UVars.UContext.instance uc in
    if not (CArray.is_empty qvars) then nYI "sort poly inductives"
    else
      let state, vars = CArray.fold_left_map (fun s l -> fst (name_universe_level s l), l) state vars in
      let csts = univs_of_csts uc in
      begin match mie.mind_entry_variance with
      | None ->
          let state, up, gls = universe_decl.API.Conversion.embed ~depth state (NonCumul ((Array.to_list vars,loose_udecl),(csts,loose_udecl))) in
          state, (fun i -> E.mkApp uideclc i [up]), gls
      | Some variance ->
          assert(Array.length variance = Array.length vars);
          let uv = Array.map2 (fun x y -> (x,y)) vars variance |> Array.to_list in
          let state, up, gls = universe_decl.API.Conversion.embed ~depth state (Cumul((uv,loose_udecl),(csts,loose_udecl))) in
          state, (fun i -> E.mkApp uideclc i [up]), gls
      end

[%%if coq = "9.0" || coq = "9.1"]
let merge_ucontext sigma cs =
  Evd.merge_context_set UState.univ_flexible sigma (snd (UVars.UContext.to_context_set cs))
[%%else]
let merge_ucontext sigma cs =
  let (qs, us), (qcst, ucst) = UVars.UContext.to_context_set cs in
  Evd.merge_sort_context_set UState.univ_flexible sigma ((qs, qcst), (us, ucst))
[%%endif]

let inductive_entry2lp ~depth coq_ctx constraints state ~loose_udecl e =
  let open ComInductive.Mind_decl in
  let open Entries in
  let { mie; nuparams; univ_binders; implicits; uctx } = e in
  let i_impls, k_impls =
    List.map (fun (i,k) ->
      List.map binding_kind_of_manual_implicit i,
      List.map (List.map binding_kind_of_manual_implicit) k) implicits
    |> List.split in
  let indno = List.length mie.mind_entry_inds in
  let state =
    S.update engine state (fun e ->
      { e with sigma = merge_universe_context_set UState.univ_flexible e.sigma uctx}) in
  let upoly = ucontext_of_mind_entry univ_binders mie in
  let mie = unabstract_mind_entry univ_binders mie in
  let state = match upoly with
    | None -> state
    | Some cs -> S.update engine state (fun e ->
        { e with sigma = merge_ucontext e.sigma cs }) (* ???? *) in
  let state, upoly_decl_of, upoly_decl_gls = upoly_decl_of ~depth state ~loose_udecl mie upoly in
  let allparams = mie.mind_entry_params in
  let allparams = Vars.lift_rel_context indno allparams in
  let kind = mie.mind_entry_finite in
  let nuparamsno =
    match nuparams with
    | Some x -> x
    | None ->
        let open Declarations in
        match kind with
        | BiFinite -> 0
        | Finite | CoFinite ->
          if (allparams <> []) then inference_nonuniform_params_off ();
          0 in
  let i_impls0 = match i_impls with [] -> [] | x :: _ -> x in
  let allparams = EConstr.of_rel_context allparams in
  let allparams = safe_combine2_impls allparams i_impls0 ~default2:Glob_term.Explicit |> param2ctx in
  let nuparams, params = CList.chop nuparamsno allparams in
  let one_ind ind k_impls =
    let id = ind.mind_entry_typename in
    let typ = EConstr.of_constr ind.mind_entry_arity in
    let constructors = List.combine ind.mind_entry_consnames ind.mind_entry_lc in
    let constructors = safe_combine2_impls constructors k_impls ~default2:[] |>
      List.map (fun ((id,typ),_impls) ->
        (* FIXME, arity could be longer *)
        { id; arity = nuparams; typ = EConstr.of_constr typ }) in
    { nuparams; id; typ; kind; constructors } in
  let rec pad_impls xs ys default =
    match xs, ys with
    | [], _ -> []
    | _ :: xs, y :: ys -> y :: pad_impls xs ys default
    | _ :: xs, [] -> default :: pad_impls xs [] default in
  let k_impls = pad_impls mie.mind_entry_inds k_impls [] in
  let decls = List.map2 one_ind mie.mind_entry_inds k_impls in
  let decl = match decls with
    | [decl] -> Inductive decl
    | decls -> Mutual decls in
  let ind = { params; decl } in
  let state, i, gls = hoas_ind2lp ~depth coq_ctx state ind in
  state, upoly_decl_of i, gls @ upoly_decl_gls
;;

[%%if coq = "9.0"]
let record_entry2lp ~depth coq_ctx constraints state ~loose_udecl e =
  let open Record.Record_decl in
  let open Record.Data in
  let open Entries in
  let { mie; impls; ubinders; globnames; global_univ_decls; records; _ } = e in
  let i_impls, k_impls = match impls with
    | [i,k] ->
      List.map binding_kind_of_manual_implicit i,
      List.map (List.map binding_kind_of_manual_implicit) k
    | _ -> nYI "mutual record" in
  let ind = match mie.mind_entry_inds with
  | [ x ] -> x
  | _ -> nYI "mutual record" in
  let record = match records with
  | [ x ] -> x
  | _ -> nYI "mutual record" in
  let indno = 1 in
    
  let state = global_univ_decls |> Option.cata (fun ctx ->
      S.update engine state (fun e ->
        { e with sigma = Evd.merge_context_set UState.univ_flexible e.sigma ctx})) state in

  let upoly = ucontext_of_mind_entry ubinders mie in
  let mie = unabstract_mind_entry ubinders mie in
  let state = match upoly with
    | None -> state
    | Some cs -> S.update engine state (fun e ->
      { e with sigma = merge_ucontext e.sigma cs }) (* ???? *) in

  let state, upoly_decl_of, upoly_decl_gls = upoly_decl_of ~depth state ~loose_udecl mie upoly in

  let params = mie.mind_entry_params in
  let params = Vars.lift_rel_context indno params in

  let params = EConstr.of_rel_context params in
  let params = safe_combine2_impls params i_impls ~default2:Glob_term.Explicit |> param2ctx in
  let _paramsno = List.length params in

  let id = ind.mind_entry_typename in
  let typ = EConstr.of_constr ind.mind_entry_arity in
  let kid = List.hd ind.mind_entry_consnames in

  let fieldsno = List.length record.proj_flags in
  let kctx, _ = Term.decompose_prod_decls @@ List.hd ind.mind_entry_lc in
  let kctx = EConstr.of_rel_context kctx in
  if (List.length kctx != fieldsno) then CErrors.anomaly Pp.(str"record fields number != projections");

  let fields = List.map2 (fun { pf_coercion; pf_reversible; pf_canonical } -> 
    let open Context.Rel.Declaration in
    let coe_status = if pf_coercion then if pf_reversible then Reversible else Regular else Off in
    function
    | LocalAssum( { Context.binder_name = Anonymous },typ) ->
        { id = Id.of_string "_"; typ; extra = [Coercion coe_status; Canonical pf_canonical] }
    | LocalAssum( { Context.binder_name = Name id },typ) ->
        { id; typ; extra = [Coercion coe_status; Canonical pf_canonical] }
    | _ -> nYI "let-in in record fields"
    ) (List.rev record.proj_flags) kctx in

  let ind = { params; decl = Record { id; kid; typ; fields } } in
  let state, i, gls = hoas_ind2lp ~depth coq_ctx state ind in
  state, upoly_decl_of i, gls @ upoly_decl_gls

let lp2record_field_spec { name; is_coercion; is_canonical } =
  name,
  { Record.Internal.pf_coercion = is_coercion <> Off ;
    pf_reversible = is_coercion = Reversible ;
    pf_canonical = is_canonical;
    pf_instance = false;
    pf_priority = None;
    pf_locality = OptDefault }
[%%else]
let record_entry2lp ~depth coq_ctx constraints state ~loose_udecl (decl:Record.Record_decl.t) =
  let open Record.Record_decl in
  let open Record.Data in
  let open Entries in
  let i_impls = List.map binding_kind_of_manual_implicit decl.entry.param_impls in

  let mie = decl.entry.mie in
  let ind = match mie.mind_entry_inds with
  | [ x ] -> x
  | _ -> nYI "mutual record"
  in
  let record = match decl.records with
  | [ x ] -> x
  | _ -> nYI "mutual record" in
  let indno = 1 in

  let state =
    S.update engine state (fun e ->
        { e with sigma = merge_universe_context_set UState.univ_flexible e.sigma decl.entry.global_univs})
  in

  let upoly = ucontext_of_mind_entry decl.entry.ubinders mie in
  let mie = unabstract_mind_entry decl.entry.ubinders mie in
  let state = match upoly with
    | None -> state
    | Some cs -> S.update engine state (fun e ->
      { e with sigma = merge_ucontext e.sigma cs }) (* ???? *) in

  let state, upoly_decl_of, upoly_decl_gls = upoly_decl_of ~depth state ~loose_udecl mie upoly in

  let params = mie.mind_entry_params in
  let params = Vars.lift_rel_context indno params in

  let params = EConstr.of_rel_context params in
  let params = safe_combine2_impls params i_impls ~default2:Glob_term.Explicit |> param2ctx in

  let id = ind.mind_entry_typename in
  let typ = EConstr.of_constr ind.mind_entry_arity in
  let kid = List.hd ind.mind_entry_consnames in

  let fieldsno = List.length record.proj_flags in
  let kctx, _ = Term.decompose_prod_decls @@ List.hd ind.mind_entry_lc in
  let kctx = EConstr.of_rel_context kctx in
  if (List.length kctx != fieldsno) then CErrors.anomaly Pp.(str"record fields number != projections");

  let fields = List.map2 (fun { pf_coercion; pf_canonical } ->
    let open Context.Rel.Declaration in
    let coe_status = match pf_coercion with
      | None -> Off
      | Some { coe_reversible } -> if coe_reversible then Reversible else Regular
    in
    function
    | LocalAssum( { Context.binder_name = Anonymous },typ) ->
        { id = Id.of_string "_"; typ; extra = [Coercion coe_status; Canonical pf_canonical] }
    | LocalAssum( { Context.binder_name = Name id },typ) ->
        { id; typ; extra = [Coercion coe_status; Canonical pf_canonical] }
    | _ -> nYI "let-in in record fields"
    ) (List.rev record.proj_flags) kctx in

  let ind = { params; decl = Record { id; kid; typ; fields } } in
  let state, i, gls = hoas_ind2lp ~depth coq_ctx state ind in
  state, upoly_decl_of i, gls @ upoly_decl_gls

let lp2record_field_spec { name; is_coercion; is_canonical } =
  let pf_coercion = match is_coercion with
    | Off -> None
    | Reversible -> Some { Record.Data.coe_reversible = true; coe_local = false }
    | _ -> Some { coe_reversible= false; coe_local = false }
  in
  name,
  { Record.Data.pf_coercion;
    pf_canonical = is_canonical;
    pf_instance = None;
  }
[%%endif]

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2" || coq = "9.3"]
let merge_universe_context state uctx =
  S.update engine state (fun e -> { e with sigma = Evd.merge_universe_context e.sigma uctx })
[%%endif]

(* ********************************* }}} ********************************** *)
(* ****************************** API ********************************** *)

module CtxReadbackCache = Ephemeron.K1.Make(struct
  type t = E.hyps
  let equal = (==)
  let hash = Hashtbl.hash
end)
let ctx_cache_lp2c = CtxReadbackCache.create 1

let get_current_env_sigma ~depth hyps constraints state =
  let hyps = E.of_hyps hyps in
  let state, _, changed, gl1 = elpi_solution_to_coq_solution ~eta_contract_solution:true ~calldepth:depth constraints state in
  if changed then CtxReadbackCache.reset ctx_cache_lp2c;
  let state, coq_ctx, gl2 =
    match CtxReadbackCache.find ctx_cache_lp2c hyps with
    | (c,e,d) when d == depth && e == Global.env () -> state, c, []
    | _ ->
      of_elpi_ctx ~calldepth:depth constraints depth
        (preprocess_context (fun _ -> true) hyps)
        state (empty_conv_context ~options:(get_options ~depth hyps state) state)
    | exception Not_found -> 
        of_elpi_ctx ~calldepth:depth constraints depth
          (preprocess_context (fun _ -> true) hyps)
          state (empty_conv_context ~options:(get_options ~depth hyps state) state)
  in
  CtxReadbackCache.reset ctx_cache_lp2c;
  CtxReadbackCache.add ctx_cache_lp2c hyps (coq_ctx,Global.env (),depth);
  state, coq_ctx, get_sigma state, gl1 @ gl2
;;

let get_global_env_current_sigma ~depth hyps constraints state =
  let hyps = E.of_hyps hyps in
  let state, _, changed, gls = elpi_solution_to_coq_solution ~eta_contract_solution:true ~calldepth:depth constraints state in
  let coq_ctx = empty_conv_context ~options:(get_options ~depth hyps state) state in
  let coq_ctx = { coq_ctx with env = Environ.set_universes (Evd.universes (get_sigma state)) coq_ctx.env } in
  state, coq_ctx, get_sigma state, gls
;;

let rec lp2goal ~depth hyps syntactic_constraints state t =
  match get_goal_ref ~depth (E.constraints syntactic_constraints) state t with
  | Closed_by_side_effect -> assert false
  | Not_a_goal -> assert false
  | Open {ctx; evar = k; scope; args} ->
    let state, _, changed, gl1 =
      elpi_solution_to_coq_solution ~eta_contract_solution:true ~calldepth:depth syntactic_constraints state in
    if changed then lp2goal ~depth hyps syntactic_constraints state t
    else
    let visible_set = dblset_of_canonical_ctx ~depth Int.Set.empty scope in
    let state, coq_ctx, gl2 =
      of_elpi_ctx ~calldepth:depth syntactic_constraints depth
        (preprocess_context (fun x -> Int.Set.mem x visible_set)
          (U.lp_list_to_list ~depth ctx |>
            List.map (fun hsrc -> { E.hdepth = depth; E.hsrc })))
        state
        (empty_conv_context ~options:(get_options ~depth hyps state) state) in
    state, (coq_ctx, k, args), gl1@gl2

let goal2lp ~depth syntactic_constraints state coq_ctx k =
  let calldepth = depth in
  let state = hide_cleared_section_vars state k in
  let env = get_section_env state in
  let sigma = get_sigma state in
  let state, elpi_goal_evar, elpi_raw_goal_evar, evar_decls =
    in_elpi_evar ~calldepth k state in
  let evar_concl, goal_ctx, _goal_env =
    info_of_undefined_evar ~env ~sigma k in

  let same_ctx sigma c1 c2 =
    let eq_named_declaration =
      Context.Named.Declaration.equal (EConstr.ERelevance.equal sigma) (EConstr.eq_constr sigma) in
    CList.equal eq_named_declaration c1 c2 in
  
  if same_ctx sigma coq_ctx.proof goal_ctx then
    (* the proof variables are not necessarily bound right after calldepth,
       hence we pass them explicitly, oldest first *)
    let args =
      List.rev_map (fun d ->
        E.mkConst @@ Names.Id.Map.find (Context.Named.Declaration.get_id d) coq_ctx.name2db)
        coq_ctx.proof in
    let state, hyps, raw_ev, ev, goal_ty, gls =
      in_elpi_evar_concl ~args evar_concl ~raw_uvar:elpi_raw_goal_evar elpi_goal_evar
        coq_ctx ~calldepth ~depth state in
    Result.Ok (state, in_elpi_goal state ~args:[] ~hyps ~raw_ev ~ty:goal_ty ~ev, evar_decls@gls)
  else
    Result.Error goal_ctx

let constr2lp ~depth ?(calldepth=depth) coq_ctx _constraints state t =
  constr2lp coq_ctx ~calldepth ~depth state t

let lp2constr ~depth coq_ctx constraints state t =
  lp2constr constraints coq_ctx ~depth state t

let lp2constr_closed = lp2constr

let constr2lp_closed = constr2lp

let lp2constr_closed_ground ~depth ctx csts state t =
  let state, t1, _ as res = lp2constr ~depth ctx csts state t in
  if not (Evarutil.is_ground_term (get_sigma state) t1) then
    raise API.Conversion.(TypeErr(TyName"closed_term",depth,t));
  res

let constr2lp_closed_ground ~depth ?calldepth ctx csts state t =
  assert (Evarutil.is_ground_term (get_sigma state) t);
  constr2lp ~depth ?calldepth ctx csts state t

let lp2skeleton ~depth coq_ctx constraints state t =
  let coq_ctx = { coq_ctx with options = { coq_ctx.options with hoas_holes = Some Implicit }} in
  let state = S.set skeleton_locs state (Some (0, Int.Map.empty)) in
  let state, t, gls = lp2constr coq_ctx constraints ~depth state t in
  let locs = match S.get skeleton_locs state with Some (_,m) -> m | None -> assert false in
  let state = S.set skeleton_locs state None in
  let sigma = get_sigma state in
  let gt = Rocq_elpi_utils.detype ?keepunivs:coq_ctx.options.keepunivs coq_ctx.env sigma t in
  let gt =
    let is_GRef_hole x =
      match DAst.get x with
      | Glob_term.GRef(r,None) -> Environ.QGlobRef.equal coq_ctx.env r (Rocqlib.lib_ref "elpi.hole")
      | _ -> false in
    let is_GRef_located x =
      match DAst.get x with
      | Glob_term.GRef(r,None) -> Environ.QGlobRef.equal coq_ctx.env r (Rocqlib.lib_ref "elpi.located")
      | _ -> false in
    let rec map x = match DAst.get x with
      | Glob_term.GApp(hd,id :: t :: rest) when is_GRef_located hd ->
          let loc =
            match DAst.get id with
            | Glob_term.GInt n -> Int.Map.find_opt (snd (Uint63.to_int2 n)) locs
            | _ -> assert false in
          let t = map t in
          let t = DAst.make ?loc (DAst.get t) in
          if rest = [] then t
          else DAst.make ?loc:x.CAst.loc @@ Glob_term.GApp(t,List.map map rest)
      | Glob_term.GEvar _ -> mkGHole
      | Glob_term.GApp(hd,args) when is_GRef_hole hd ->
          let _, marker_real_args = CList.split_when is_GRef_hole args in
          let real_args = List.tl marker_real_args in
          if real_args = [] then mkGHole
          else DAst.make @@ Glob_term.GApp(mkGHole,List.map map real_args)
      | _ when is_GRef_hole x -> mkGHole
      | _ -> Glob_ops.map_glob_constr map x in
    map gt in
  state, gt, gls

(* {{{  Declarations.module_body -> elpi ********************************** *)

type module_item =
  | Module of Names.ModPath.t * module_item list
  | ModuleType of Names.ModPath.t
  | Gref of Names.GlobRef.t
  | Functor of Names.ModPath.t * Names.ModPath.t list
  | FunctorType of Names.ModPath.t * Names.ModPath.t list

[%%if coq = "9.0"]
type 'a generic_module_body = 'a Declarations.generic_module_body
let module_view m = m.Declarations.mod_type
let mod_type m = m.Declarations.mod_type

let rec functor_params x =
  let open Declarations in
  match x with
  | MoreFunctor(_,{ mod_type_alg = Some (MENoFunctor (MEident mod_mp)) },rest) -> mod_mp :: functor_params rest
  | _ -> [] (* XXX non trivial functors, eg P : X with type a = nat, are badly described (no params) *)
[%%else]
type 'a generic_module_body = 'a Mod_declarations.generic_module_body
let module_view m = Mod_declarations.mod_type m
let mod_type = Mod_declarations.mod_type

let rec functor_params x =
  let open Declarations in
  match x with
  | MoreFunctor (_, mtb, rest) ->
    begin match Mod_declarations.mod_type_alg mtb with
    | Some (MENoFunctor (MEident mod_mp)) -> mod_mp :: functor_params rest
    | _ -> [] (* XXX *)
    end
  | _ -> [] (* XXX non trivial functors, eg P : X with type a = nat, are badly described (no params) *)
[%%endif]

let rec in_elpi_module_item ~depth path state (name, item) =
  let open Declarations in
  match item with
  | SFBconst _ ->
      [Gref (GlobRef.ConstRef (Constant.make2 path name))]
  | SFBmind { mind_packets } ->
      CList.init (Array.length mind_packets) (fun i -> Gref (GlobRef.IndRef (MutInd.make2 path name,i)))
  | SFBrules _ -> nYI "rewrite rules"
  | SFBmodule b ->
    let mod_mp = MPdot (path, name) in
    begin match module_view b with
    | NoFunctor _ -> [Module (mod_mp,in_elpi_module ~depth state mod_mp b) ]
    | (MoreFunctor _ as l) -> [Functor(mod_mp,functor_params l)]
    end
  | SFBmodtype m ->
    let mod_mp = MPdot (path, name) in
    begin match module_view m with
    | NoFunctor _ -> [ModuleType mod_mp]
    | (MoreFunctor _ as l) -> [FunctorType (mod_mp,functor_params l)]
    end

and in_elpi_module : 'a. depth:int -> API.Data.state -> ModPath.t -> 'a generic_module_body -> module_item list =
  fun ~depth state mp mb ->
  match mod_type mb with
  | Declarations.MoreFunctor _ -> nYI "functors"
  | Declarations.NoFunctor contents ->
      let l =
        CList.map (in_elpi_module_item ~depth mp state) contents in
      CList.flatten l

let rec in_elpi_modty_item (name, item) = match item with
  | Declarations.SFBconst _ ->
      [ Label.to_string name ]
  | Declarations.SFBmind _ ->
      [ Label.to_string name ]
  | SFBrules _ -> nYI "rewrite rules"
  | Declarations.SFBmodule mb -> in_elpi_modty mb
  | Declarations.SFBmodtype _ -> []

and in_elpi_modty : 'a.'a generic_module_body -> string list =
  fun mb ->
  match mod_type mb with
  | Declarations.MoreFunctor _ -> nYI "functors"
  | Declarations.NoFunctor contents ->
      CList.flatten (CList.map in_elpi_modty_item contents)

let in_elpi_module ~depth s mp x = in_elpi_module ~depth s mp x

let in_elpi_module_type x = in_elpi_modty x

(* ********************************* }}} ********************************** *)

(* vim:set foldmethod=marker: *)
