(* rocq-elpi: Coq terms as the object language of elpi                       *)
(* license: GNU Lesser General Public License Version 2.1 or later           *)
(* ------------------------------------------------------------------------- *)

module API = Elpi.API
module E = API.RawData
module State = API.State
module P = API.RawPp
module Conv = API.Conversion
module CConv = API.ContextualConversion
module B = struct
  include API.BuiltInData
  include Elpi.Builtin
  let ioarg = API.BuiltInPredicate.ioarg
  let ioarg_any = API.BuiltInPredicate.ioarg_any
  let ioargC = API.BuiltInPredicate.ioargC
  let ioargC_flex = API.BuiltInPredicate.ioargC_flex
  (* let ioarg_flex = API.BuiltInPredicate.ioarg_flex *)
  let ioarg_poly s = { ioarg_any with API.Conversion.ty = API.Conversion.TyName s }

  let listC (d : ('a,'h,'cst) CConv.t) =
    let embed ~depth h cst s l =
      let s, l, eg = API.Utils.map_acc (d.CConv.embed ~depth h cst ) s l in
      s, API.Utils.list_to_lp_list l, eg in
    let readback ~depth h cst s t =
      API.Utils.map_acc (d.CConv.readback ~depth h cst) s
        (API.Utils.lp_list_to_list ~depth t)
    in
    let pp fmt l =
      Format.fprintf fmt "[%a]" (API.RawPp.list d.CConv.pp ~boxed:true "; ") l in
    { CConv.embed; readback;
      ty = TyApp ("list",d.CConv.ty,[]);
      pp;
      pp_doc = (fun fmt () -> ()); constants = []; }

end
module Pred = API.BuiltInPredicate
module U = API.Utils

module CNotation = Notation

open Names

open Rocq_elpi_utils
open Rocq_elpi_HOAS

let string_of_ppcmds options pp =
  let b = Buffer.create 512 in
  let fmt = Format.formatter_of_buffer b in
  Format.pp_set_margin fmt options.ppwidth;
  Format.fprintf fmt "@[%a@]" Pp.pp_with pp;
  Format.pp_print_flush fmt ();
  Buffer.contents b

(* The message of a pretyping error, prefixed by its location (if any) in the
   format used by Elpi, e.g. File "./foo.v", line 3, column 4, characters 30-33:
   See coq.diagnostic->loc *)
let string_of_pretype_error options e env sigma err =
  let _, info = Exninfo.capture e in
  let msg = Himsg.explain_pretype_error env sigma err in
  let msg =
    match Loc.get_loc info with
    | Some loc -> Pp.(str (API.Ast.Loc.show (Rocq_elpi_utils.of_coq_loc loc)) ++ fnl () ++ msg)
    | None -> msg in
  string_of_ppcmds options msg

(* Parses the location header of a message, as printed by Elpi's Ast.Loc.pp.
   This is a horrible HACK *)
let loc_header_rex =
  Str.regexp "File \"\\([^\"]*\\)\", line \\([0-9]+\\), column \\([0-9]+\\), characters \\([0-9]+\\)-\\([0-9]+\\):\n?"

let parse_loc_header s =
  if Str.string_match loc_header_rex s 0 then
    let g n = Str.matched_group n s in
    let source_start = int_of_string (g 4) in
    let loc = {
      API.Ast.Loc.client_payload = None;
      source_name = g 1;
      line = int_of_string (g 2);
      line_starts_at = source_start - int_of_string (g 3);
      source_start;
      source_stop = int_of_string (g 5);
    } in
    Some loc, Str.string_after s (Str.match_end ())
  else None, s


[%%if coq = "9.0" || coq = "9.1"]
let with_pp_options o f =
  let raw_print = !Flags.raw_print in
  let print_universes = !Detyping.print_universes in
  let print_no_symbol = !Constrextern.print_no_symbol in
  (* 8.14 let print_primitive_token = !Constrextern.print_primitive_token in*)
  let print_implicits = !Constrextern.print_implicits in
  let print_coercions = !Constrextern.print_coercions in
  let print_parentheses = !Constrextern.print_parentheses in
  let print_projections = !Constrextern.print_projections in
  let print_evar_arguments = !Detyping.print_evar_arguments in
  let f =
    match o with
    | All ->
        Flags.raw_print := true;
        f
    | Most ->
        Flags.raw_print := false;
        Detyping.print_universes := false;
        Constrextern.print_no_symbol := true;
        (* 8.14 Constrextern.print_primitive_token := true; *)
        Constrextern.print_implicits := true;
        Constrextern.print_coercions := true;
        Constrextern.print_parentheses := true;
        Constrextern.print_projections := false;
        Detyping.print_evar_arguments := false;
        f
    | Normal ->
        (* If no preference is given, we print using Coq's current value *)
        f
  in
  try
    let rc = f () in
    Flags.raw_print := raw_print;
    Detyping.print_universes := print_universes;
    Constrextern.print_no_symbol := print_no_symbol;
    (* 8.14 Constrextern.print_primitive_token := print_primitive_token; *)
    Constrextern.print_implicits := print_implicits;
    Constrextern.print_coercions := print_coercions;
    Constrextern.print_parentheses := print_parentheses;
    Constrextern.print_projections := print_projections;
    Detyping.print_evar_arguments := print_evar_arguments;
    rc
  with reraise ->
    Flags.raw_print := raw_print;
    Detyping.print_universes := print_universes;
    Constrextern.print_no_symbol := print_no_symbol;
    (* 8.14 Constrextern.print_primitive_token := print_primitive_token; *)
    Constrextern.print_implicits := print_implicits;
    Constrextern.print_coercions := print_coercions;
    Constrextern.print_parentheses := print_parentheses;
    Constrextern.print_projections := print_projections;
    Detyping.print_evar_arguments := print_evar_arguments;
    raise reraise

let extern_constr_flagged () = Constrextern.extern_constr
let pr_constr_expr_n_flagged () = Ppconstr.pr_constr_expr_n
let pr_econstr_env_flagged () = Printer.pr_econstr_env
let pr_named_decl_flagged () = Printer.pr_named_decl
let pr_named_context_flagged () = Printer.pr_named_context
let empty_extern_env () = Constrextern.empty_extern_env
[%%else]
let flags_of_pp_options o =
  match o with
  | Normal -> PrintingFlags.current()
  | All -> PrintingFlags.(make_raw @@ current())
  | Most -> {
      detype = {
        (PrintingFlags.Detype.current_ignore_raw()) with
        universes = false;
        evar_instances = false;
      };
      extern = {
        (PrintingFlags.Extern.current_ignore_raw()) with
        notations = false;
        implicits = true;
        coercions = true;
        parentheses = true;
        projections = false;
      };
    }

let with_pp_options o f =
  f (flags_of_pp_options o)

let extern_constr_flagged flags env sigma c =
  Constrextern.extern_constr ~flags env sigma c
let pr_constr_expr_n_flagged flags env sigma lev expr =
  Ppconstr.pr_constr_expr_n ~flags:(Ppconstr.of_printing_flags flags) env sigma lev expr
let pr_econstr_env_flagged flags env sigma c =
  Printer.pr_econstr_env ~flags env sigma c
let pr_named_decl_flagged flags env sigma d =
  Printer.pr_named_decl ~flags env sigma d
let pr_named_context_flagged flags env sigma d =
  Printer.pr_named_context ~flags env sigma d
let empty_extern_env () = Constrextern.empty_extern_env ~flags:(PrintingFlags.Extern.current())
[%%endif]


[%%if coq = "9.0" || coq = "9.1" || coq = "9.2"]
let pr_named_context_of options env sigma =
  let make_decl_list env d pps =
    with_pp_options options.pp (fun flags -> pr_named_decl_flagged flags env sigma d) :: pps in
  let psl = List.rev (Environ.fold_named_context make_decl_list env ~init:[]) in
  Pp.(v 0 (prlist_with_sep (fun _ -> ws 2) (fun x -> x) psl))
[%%else]
let pr_named_context_of options env sigma =
  let make_decl_list env status d pps =
    with_pp_options options.pp (fun flags -> pr_named_decl_flagged flags env sigma (Some status) d) :: pps in
  let psl = List.rev (Environ.fold_named_context make_decl_list env ~init:[]) in
  Pp.(v 0 (prlist_with_sep (fun _ -> ws 2) (fun x -> x) psl))
[%%endif]

let with_no_tc ~no_tc f sigma =
  if no_tc then
    let typeclass_evars = Evd.get_typeclass_evars sigma in
    let sigma = Evd.set_typeclass_evars sigma Evar.Set.empty in
      let sigma, rc = f sigma in
      let typeclass_evars = Evar.Set.filter (fun x ->
        try ignore (Evd.find_undefined sigma x); true
        with Not_found -> false) typeclass_evars in
      let sigma = Evd.set_typeclass_evars sigma typeclass_evars in
      sigma, rc
  else f sigma

let pr_econstr_env options env sigma t =
  with_pp_options options.pp (fun flags ->
    let expr = extern_constr_flagged flags env sigma t in
    let expr =
      let rec aux () ({ CAst.v } as orig) = match v with
      | Constrexpr.CEvar _ -> CAst.make @@ Constrexpr.CHole(None)
      | _ -> Constrexpr_ops.map_constr_expr_with_binders (fun _ () -> ()) aux () orig in
      if options.hoas_holes = Some Heuristic then aux () expr else expr in
    pr_constr_expr_n_flagged flags env sigma options.pplevel expr)

let tactic_mode : bool State.component = State.declare_component ~name:"rocq-elpi:tactic-mode" ~descriptor:interp_state
  ~pp:(fun fmt x -> Format.fprintf fmt "%b" x)
  ~init:(fun () -> false)
  ~start:(fun x -> x) ()

let base =
  API.State.declare_component ~name:"rocq-elpi:base" ~descriptor:interp_state
    ~init:(fun () -> None)
    ~pp:(fun fmt -> function Some _ -> () | None -> ())
    ~start:(fun x -> x) ()

let abstract__grab_global_env_keep_sigma api thunk = (); (fun state ->
  let uctx, state, result, gls = thunk state in
  Rocq_elpi_HOAS.grab_global_env ~uctx state, result, gls)

let grab_global_env__drop_sigma_univs_if_option_is_set options api thunk = (); (fun state ->
  if State.get tactic_mode state then
    Rocq_elpi_utils.err Pp.(strbrk ("API " ^ api ^ " cannot be used in tactics"));
  let uctx, state, result, gls = thunk state in
  match options with
  | { keepunivs = Some false } -> Rocq_elpi_HOAS.grab_global_env_drop_univs_and_sigma state, result, gls
  | _ -> Rocq_elpi_HOAS.grab_global_env ~uctx state, result, gls)

let grab_global_env api thunk = (); (fun state ->
  if State.get tactic_mode state then
    Rocq_elpi_utils.err Pp.(strbrk ("API " ^ api ^ " cannot be used in tactics"));
  let uctx, state, result, gls = thunk state in
  Rocq_elpi_HOAS.grab_global_env ~uctx state, result, gls)

(* This is for stuff that is not monotonic in the env, eg section closing *)
let grab_global_env_drop_sigma api thunk = (); (fun state ->
  if State.get tactic_mode state then
    Rocq_elpi_utils.err Pp.(strbrk ("API " ^ api ^ " cannot be used in tactics"));
  let state, result, gls = thunk state in
  Rocq_elpi_HOAS.grab_global_env_drop_sigma state, result, gls)

let grab_global_env_drop_sigma_keep_univs api thunk = (); (fun state ->
  if State.get tactic_mode state then
    Rocq_elpi_utils.err Pp.(strbrk ("API " ^ api ^ " cannot be used in tactics"));
  let uctx, state, result, gls = thunk state in
  Rocq_elpi_HOAS.grab_global_env_drop_sigma_keep_univs ~uctx state, result, gls)

let bool = B.bool
let int = B.int
let list = B.list
let pair = B.pair
let option = B.option

let mk_algebraic_super x = Sorts.super x

(* I don't want the user to even know that algebraic universes exist *)

let univ_super state u v =
  let state, u = match u with
  | Sorts.(Set | Prop | SProp) -> state, u
  | _ ->
    let ul = Rocq_elpi_HOAS.univ_of_sort u in
    if Univ.Universe.is_level ul then state, u
    else
      let state, (_,w) = new_univ_level_variable state in
      let w = Sorts.sort_of_univ w in
      add_universe_constraint state (constraint_leq u w), w in
    add_universe_constraint state (constraint_leq (mk_algebraic_super u) v)

let univ_product state s1 s2 =
  let s = Typeops.sort_of_product (get_global_env state) s1 s2 in
  let state, (_,v) = new_univ_level_variable state in
  let v = Sorts.sort_of_univ v in
  let state = add_universe_constraint state (constraint_leq s v) in
  state, v

let constr2lp ~depth hyps constraints state t =
  constr2lp ~depth hyps constraints state t

let constr2lp_closed ~depth hyps constraints state t =
  constr2lp_closed ~depth hyps constraints state t

let constr2lp_closed_ground ~depth hyps constraints state t =
  constr2lp_closed_ground ~depth hyps constraints state t

let clauses_for_later_interp : _ State.component =
  State.declare_component ~name:"rocq-elpi:clauses_for_later" ~descriptor:interp_state
    ~init:(fun () -> [])
    ~start:(fun x -> x)
    ~pp:(fun fmt l ->
       List.iter (fun (dbname, code,vars,scope) ->
         Format.fprintf fmt "db:%s code:%a scope:%a\n"
              (String.concat "." dbname)
            Elpi.API.Pp.Ast.program code Rocq_elpi_utils.pp_scope scope) l) ()

let term = {
  CConv.ty = Conv.TyName "term";
  pp_doc = (fun fmt () -> Format.fprintf fmt "A Coq term containing evars");
  pp = (fun fmt t -> Format.fprintf fmt "@[%a@]" Pp.pp_with ( (Printer.pr_econstr_env (Global.env()) Evd.empty t)));
  readback = lp2constr;
  embed = constr2lp;
  constants = [];
}
let failsafe_term = {
  CConv.ty = Conv.TyName "term";
  pp_doc = (fun fmt () -> Format.fprintf fmt "A Coq term containing evars");
  pp = (fun fmt t -> Format.fprintf fmt "@[%a@]" Pp.pp_with ( (Printer.pr_econstr_env (Global.env()) Evd.empty t)));
  readback = (fun ~depth coq_ctx csts s t -> lp2constr ~depth { coq_ctx with options = { coq_ctx.options with failsafe = true }} csts s t);
  embed = constr2lp;
  constants = [];
}

let proof_context : (full conv_context, API.Data.constraints) CConv.ctx_readback =
  fun ~depth hyps constraints state ->
    let state, proof_context, _, gls = get_current_env_sigma ~depth hyps constraints state in
    state, proof_context, constraints, gls

let closed_term = {
  CConv.ty = Conv.TyName "term";
  pp_doc = (fun fmt () -> Format.fprintf fmt "A closed Coq term");
  pp = (fun fmt t -> Format.fprintf fmt "@[%a@]" Pp.pp_with ( (Printer.pr_econstr_env (Global.env()) Evd.empty t)));
  readback = lp2constr_closed;
  embed = constr2lp_closed;
  constants = [];
}
let global : (empty conv_context, API.Data.constraints) CConv.ctx_readback =
  fun ~depth hyps constraints state ->
    let state, proof_context, _, gls = get_global_env_current_sigma ~depth hyps constraints state in
    state, proof_context, constraints, gls

let closed_ground_term = {
  CConv.ty = Conv.TyName "term";
  pp_doc = (fun fmt () -> Format.fprintf fmt "A ground, closed, Coq term");
  pp = (fun fmt t -> Format.fprintf fmt "@[%a@]" Pp.pp_with ( (Printer.pr_econstr_env (Global.env()) Evd.empty t)));
  readback = lp2constr_closed_ground;
  embed = constr2lp_closed_ground;
  constants = [];
}

let term_skeleton =  {
  CConv.ty = Conv.TyName "term";
  pp_doc = (fun fmt () -> Format.fprintf fmt "A Coq term containing holes");
  pp = (fun fmt t ->
      let env = Global.env() in
      let sigma = Evd.from_env env in
      Format.fprintf fmt "@[%a@]" Pp.pp_with ( (Printer.pr_glob_constr_env env sigma t)));
  readback = lp2skeleton;
  embed = (fun ~depth _ _ _ _ -> assert false);
  constants = [];
}

let sealed_goal = {
  Conv.ty = Conv.TyName "sealed-goal";
  pp_doc = (fun fmt () -> ());
  pp = (fun fmt _ -> Format.fprintf fmt "TODO");
  embed = sealed_goal2lp;
  readback = (fun ~depth _ _ -> assert false);
  constants = [];
}

type goal = {
  caller : E.term option; (* for error messages *)
  proof_context : Rocq_elpi_HOAS.full Rocq_elpi_HOAS.conv_context;
  evar : Evar.t;
  tac_args : Rocq_elpi_arg_HOAS.coq_arg list;
}

let goal_readback ~depth hyps csts state g : State.t * goal * Conv.extra_goals =
    let state, (proof_context, evar, raw_args), gls1 = Rocq_elpi_HOAS.lp2goal ~depth hyps csts state g in
    let state, tac_args, gls2 = U.map_acc (Rocq_elpi_arg_HOAS.in_coq_arg ~depth proof_context csts) state raw_args in
    state, { caller = None; proof_context; evar; tac_args }, gls1 @ gls2

let goal_embed ~depth _ csts state { caller = tac; proof_context; evar; tac_args } =
    assert(tac_args=[]);
    match Rocq_elpi_HOAS.goal2lp ~depth csts state proof_context evar with
    | Result.Ok (st, r, gl) -> st,r,gl
    | Result.Error env ->
        let env = EConstr.Unsafe.to_named_context env in
        let old_env = proof_context.env in
        let msg =
          Pp.string_of_ppcmds
          Pp.(strbrk "coq.ltac.call-simple-ltac1: The tactic "
            ++ Option.cata (fun tac -> str (pp2string (API.RawPp.term depth) tac)) (mt ()) tac
            ++ strbrk " generates a subgoal that lives in a different context."
            ++ fnl () ++ str "Input context:" ++ fnl ()
            ++ pr_named_context_of proof_context.options old_env (get_sigma state)
            ++ fnl () ++ str "Output context:" ++ fnl ()
            ++ with_pp_options proof_context.options.pp (fun flags -> pr_named_context_flagged flags old_env (get_sigma state) env))
        in
        elpi_type_error msg

let goal : ( goal , API.Data.hyps, API.Data.constraints) CConv.t = {
  CConv.ty = Conv.TyName "goal";
  pp_doc = (fun fmt () -> ());
  pp = (fun fmt _ -> Format.fprintf fmt "TODO");
  embed = goal_embed;
  readback = (fun ~depth hyps csts st g -> goal_readback ~depth (E.of_hyps hyps) csts st g);
  constants = [];
}
let goal' : ( goal , Rocq_elpi_HOAS.full Rocq_elpi_HOAS.conv_context , API.Data.constraints) CConv.t = {
  CConv.ty = Conv.TyName "goal";
  pp_doc = (fun fmt () -> ());
  pp = (fun fmt _ -> Format.fprintf fmt "TODO");
  embed = (fun ~depth hyps csts state x -> goal_embed ~depth hyps.hyps csts state x);
  readback = (fun ~depth hyps csts state g -> goal_readback ~depth hyps.hyps csts state g);
  constants = [];
}

let tactic_arg : (Rocq_elpi_arg_HOAS.coq_arg, Rocq_elpi_HOAS.full Rocq_elpi_HOAS.conv_context, API.Data.constraints) CConv.t = {
  CConv.ty = Conv.TyName "argument";
  pp_doc = (fun fmt () -> ());
  pp = (fun fmt _ -> Format.fprintf fmt "TODO");
  embed = (fun ~depth _ _ _ _ -> assert false);
  readback = Rocq_elpi_arg_HOAS.in_coq_arg;
  constants = [];
}

(* The dual of tactic_arg: embedding of command arguments, see in_elpi_cmd.
   If raw is true the argument is passed in raw format, as
   with #[arguments(raw)], otherwise it is elaborated *)
type cmd_arg = { raw : bool; arg : Rocq_elpi_arg_HOAS.Cmd.top }
let cmd_arg : (cmd_arg, Rocq_elpi_HOAS.full Rocq_elpi_HOAS.conv_context, API.Data.constraints) CConv.t = {
  CConv.ty = Conv.TyName "argument";
  pp_doc = (fun fmt () -> ());
  pp = (fun fmt _ -> Format.fprintf fmt "TODO");
  embed = (fun ~depth coq_ctx _ state { raw; arg } ->
    let base = Option.get @@ State.get base state in
    let loc = to_coq_loc @@ State.get Rocq_elpi_builtins_synterp.invocation_site_loc state in
    Rocq_elpi_arg_HOAS.in_elpi_cmd ~loc ~depth ~base:(Rocq_elpi_glob_quotation.Runtime base) coq_ctx state
      ~mode:(if raw then Rocq_elpi_utils.Raw else Rocq_elpi_utils.Elaborated) arg);
  readback = (fun ~depth _ _ _ t -> raise (Conv.TypeErr(Conv.TyName "argument",depth,t)));
  constants = [];
}

(* coq.parse.argument *)
let elpi_cmd_arg_eoi = Procq.eoi_entry Rocq_elpi_arg_syntax.elpi_cmd_arg

let parse_cmd_arg s : Rocq_elpi_arg_HOAS.Cmd.raw =
  Procq.Entry.parse elpi_cmd_arg_eoi (Procq.Parsable.make (Gramlib.Stream.of_string s))

(* (t)%key where key is the delimiter of scope sc (given by name or delimiter) *)
let cmd_arg_in_scope sc (arg : Rocq_elpi_arg_HOAS.Cmd.raw) : Rocq_elpi_arg_HOAS.Cmd.raw =
  if sc = "" then arg else
  let sc = CNotation.normalize_scope sc in
  let key =
    match CNotation.scope_delimiters (CNotation.find_scope sc) with
    | Some key -> key
    | None -> err Pp.(str "coq.parse.argument: scope " ++ str sc ++ str " has no delimiting key") in
  match arg with
  | Rocq_elpi_arg_HOAS.Cmd.Term t ->
      Rocq_elpi_arg_HOAS.Cmd.Term (CAst.make ?loc:t.CAst.loc @@
        Constrexpr.CDelimiters(Constrexpr.DelimUnboundedScope, key, t))
  | x -> x

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2"]
let empty_glob_sign env = Genintern.empty_glob_sign ~strict:true env
[%%else]
let empty_glob_sign env = Genintern.empty_glob_sign ~strict:true env UnivNames.empty_binders
[%%endif]

let goals_of_term state proof_context proof =
  let env = proof_context.env in
  let sigma = get_sigma state in
  let evars_of_term c =
    let rec evrec env (acc_set,acc_rev_l as acc) c =
      match EConstr.kind sigma c with
      | Constr.Evar (n, l) ->
        if Evar.Set.mem n acc_set then
          acc
        else
          let acc = Evar.Set.add n acc_set, n :: acc_rev_l in
          SList.Skip.fold (evrec env) acc l
      | Constr.Proj (_, _, c) ->
        let t = Retyping.get_type_of env sigma c in
        let acc = evrec env acc t in
        evrec env acc c
      | _ -> Termops.fold_constr_with_full_binders env sigma EConstr.push_rel evrec env acc c
    in
    let _, rev_l = evrec env (Evar.Set.empty, []) c in
    List.rev rev_l in
  let subgoals = evars_of_term proof in
  let free_evars =
    let cache = Evarutil.create_undefined_evars_cache () in
    let map ev =
      let EvarInfo evi = Evd.find sigma ev in
      let fevs = lazy (Evarutil.filtered_undefined_evars_of_evar_info ~cache sigma evi) in
      (ev, fevs)
    in
    List.map map subgoals in
  let shelved_subgoals, subgoals =
    CList.partition
      (fun g ->
          CList.exists (fun (tgt, lazy evs) -> not (Evar.equal g tgt) && Evar.Set.mem g evs) free_evars)
      subgoals in
  shelved_subgoals, subgoals

let id = Rocq_elpi_builtins_synterp.id

let flag name = { (B.unspec bool) with Conv.ty = Conv.TyName name }

(* Unfortunately the data type is not symmeteric *)
let indt_decl_in = {
  CConv.ty = Conv.TyName "indt-decl";
  pp_doc = (fun fmt () -> Format.fprintf fmt "Declaration of an inductive type");
  pp = (fun fmt _ -> Format.fprintf fmt "mutual_inductive_entry");
  readback = (fun ~depth ctx csts state t -> lp2inductive_entry ~depth ctx csts state t);
  embed = (fun ~depth ctx csts state t -> assert false);
  constants = [];
}
let indt_decl_out = {
  CConv.ty = Conv.TyName "indt-decl";
  pp_doc = (fun fmt () -> Format.fprintf fmt "Declaration of an inductive type");
  pp = (fun fmt _ -> Format.fprintf fmt "mutual_inductive_entry");
  readback = (fun ~depth ctx csts state t -> assert false);
  embed = (fun ~depth ctx csts state t -> inductive_decl2lp ~depth ctx csts state t);
  constants = [];
}

let is_ground sigma t = Evar.Set.is_empty (Evd.evars_of_term sigma t)
let is_ground_one_inductive_entry sigma { Entries.mind_entry_arity; mind_entry_lc } =
  is_ground sigma (EConstr.of_constr mind_entry_arity) &&
  List.for_all (is_ground sigma) @@ List.map EConstr.of_constr mind_entry_lc
let is_ground_rel_ctx_entry sigma rc =
  is_ground sigma @@ EConstr.of_constr @@ Context.Rel.Declaration.get_type rc &&
  Option.cata (fun x -> is_ground sigma @@ EConstr.of_constr x) true @@ Context.Rel.Declaration.get_value rc
let is_mutual_inductive_entry_ground { Entries.mind_entry_params; mind_entry_inds } sigma =
  List.for_all (is_ground_rel_ctx_entry sigma) mind_entry_params &&
  List.for_all (is_ground_one_inductive_entry sigma) mind_entry_inds

[%%if coq = "9.0" || coq = "9.1"]
let evd_merge_sort_context_set rigid = Evd.merge_sort_context_set rigid
let check_univ_decl =  UState.check_univ_decl
let univ_csts_to_list = Univ.Constraints.elements
let univs_of_csts = UState.constraints
let ucsts_filter = Univ.Constraints.filter
let default_polyflags = false
[%%else]
let evd_merge_sort_context_set rigid = Evd.merge_sort_context_set rigid
let check_univ_decl =  UState.check_univ_decl
let univ_csts_to_list = Univ.UnivConstraints.elements
let univs_of_csts x = PConstraints.univs @@ UState.constraints x
let ucsts_filter = Univ.UnivConstraints.filter
let default_polyflags = PolyFlags.default
[%%endif]

let handle_uinst_option_for_inductive ~depth options i state =
  match options.uinstance with
  | NoInstance ->
      let state, term = fresh_global_instance_in_state ~rigid:UState.univ_flexible_alg state (GlobRef.IndRef i) in
      snd @@ Constr.destInd term, state, []
  | ConcreteInstance i -> i, state, []
  | VarInstance (v_head, v_args, v_depth) ->
      let v' = U.move ~from:v_depth ~to_:depth (E.mkUnifVar v_head ~args:v_args state) in
      let state, term = fresh_global_instance_in_state ~rigid:UState.univ_flexible_alg state (GlobRef.IndRef i) in
      let uinst = snd @@ Constr.destInd term in
      let state, lp_uinst, extra_goals = uinstance.Conv.embed ~depth state uinst in
      uinst, state, API.Conversion.Unify (v', lp_uinst) :: extra_goals

(* FIXME PARTIAL API
 *
 * Record foo A1..Am := K { f1; .. fn }.   -- m params, n fields
 * Canonical c (x1 : b1)..(xk : bk) := K p1..pm t1..tn.
 *
 *   fi v1..vm ? rest1  ==  (ci w1..wr) rest2
 *
 *   ?i : bi
 *   vi =?= pi[xi/?i]
 *   wi =?= ui[xi/?i]
 *   ?  == c ?1 .. ?k
 *   rest1 == rest2
 *   ?j =<= (ci w1..wr)    -- default proj, ti = xj
 *   ci == gr
 *
 *   unif (const fi) [V1,..VM, C | R1] (const ci) [W1,..WR| R2] M U :-
 *     of (app[c, ?1,..?k]) _ CR, -- saturate
 *     hd-beta CR [] (indc _) [P1,..PM,T1,..TN],
 *     unify-list-U Vi Pi,
 *     Ti = app[const ci|U1,..,UN],
 *     unify-list-U Wi Ui,
 *     unify-eq C CR,
 *     unify-list-eq R1 R2.
 *
 *)
[%%if coq = "9.0"]
let build_of_sort = API.AlgebraicData.B (fun s -> Structures.ValuePattern.Sort_cs (Sorts.family s))
let match_of_sort =
  let open API.AlgebraicData in let open Structures.ValuePattern in
  MS (fun ~ok ~ko p state -> match p with
        | Sort_cs Sorts.InSet -> ok Sorts.set state
        | Sort_cs Sorts.InProp -> ok Sorts.prop state
        | Sort_cs Sorts.InType ->
              let state, (_,u) = new_univ_level_variable state in
              let u = Sorts.sort_of_univ u in
              ok u state
        | _ -> ko state)
[%%else]
let build_of_sort = API.AlgebraicData.B (fun s -> Structures.ValuePattern.Sort_cs (UnivGen.QualityOrSet.of_sort s))
let match_of_sort =
  let open API.AlgebraicData in let open Structures.ValuePattern in
  MS (fun ~ok ~ko p state -> match p with
        | Sort_cs UnivGen.QualityOrSet.Set -> ok Sorts.set state
        | Sort_cs UnivGen.QualityOrSet.(Qual (QConstant QProp)) -> ok Sorts.prop state
        | Sort_cs UnivGen.QualityOrSet.(Qual (QConstant QType)) ->
              let state, (_,u) = new_univ_level_variable state in
              let u = Sorts.sort_of_univ u in
              ok u state
        | _ -> ko state)
[%%endif]

[%%if coq = "9.0" || coq = "9.1"]
let hint_globref = Hints.hint_globref
[%%else]
let hint_globref gr = gr
[%%endif]

[%%if coq = "9.0" || coq = "9.1"]
let abbreviation_find_interp = Abbreviation.search_abbreviation
let abbreviation_declare = Abbreviation.declare_abbreviation
[%%else]
let abbreviation_find_interp = Abbreviation.find_interp
let abbreviation_declare = Abbreviation.declare
[%%endif]

[%%if coq = "9.0" || coq = "9.1"]
let for_scheme = function
| GlobRef.ConstRef c -> c
| _ -> elpi_type_error "Register Scheme: expecing a constant."
let lookup_scheme_opt k gr =
  match gr with
  | GlobRef.IndRef ind ->
    (try Some (GlobRef.ConstRef (DeclareScheme.lookup_scheme k ind))
     with Not_found -> None)
  | _ -> None
[%%elif coq = "9.2"]
let for_scheme gr = gr
let lookup_scheme_opt k gr =
  match gr with
  | GlobRef.IndRef ind -> DeclareScheme.lookup_scheme_opt k ind
  | _ -> None
[%%else]
let for_scheme gr = gr
let lookup_scheme_opt k gr =
  DeclareScheme.lookup_scheme_opt k gr
[%%endif]

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2"]
let declare_scheme_for local k x gr =
  let ind = match x with
    | GlobRef.IndRef i -> i
    | _ -> elpi_type_error "Register_scheme: expecting an inductive" in
  DeclareScheme.declare_scheme local k (ind, for_scheme gr)
[%%else]
let declare_scheme_for local k x gr =
  DeclareScheme.declare_scheme local k (x, for_scheme gr)
[%%endif]

type scope_depth = Deep | Shallow

let scope_depth =
  let open Conv in let open API.AlgebraicData in declare {
  ty = TyName "scope-depth";
  doc = "Notation scope depth";
  pp = (fun fmt -> function
    | Deep -> Format.fprintf fmt "Deep"
    | Shallow -> Format.fprintf fmt "Shallow");
  constructors = [
    K("deep","",N, B Deep, M (fun ~ok ~ko -> function Deep -> ok | _ -> ko ()));
    K("shallow","",N, B Shallow, M (fun ~ok ~ko -> function Shallow -> ok | _ -> ko ()));
  ]
} |> CConv.(!<)


let cs_pattern =
  let open Conv in let open API.AlgebraicData in let open Structures.ValuePattern in declare {
  ty = TyName "cs-pattern";
  doc = "Pattern for canonical values";
  pp = (fun fmt -> function
    | Const_cs x -> Format.fprintf fmt "Const_cs %s" "<todo>"
    | Proj_cs x -> Format.fprintf fmt "Proj_cs %s" "<todo>"
    | Prod_cs -> Format.fprintf fmt "Prod_cs"
    | Sort_cs _ ->  Format.fprintf fmt "Sort_cs"
    | Default_cs -> Format.fprintf fmt "Default_cs");
  constructors = [
    K("cs-gref","",A(gref,N),
      B (function
          | GlobRef.ConstructRef _ | GlobRef.IndRef _ | GlobRef.VarRef _ as x -> Const_cs x
          | GlobRef.ConstRef cst as x ->
          match Structures.PrimitiveProjections.find_opt cst with
          | None -> Const_cs x
          | Some p -> Proj_cs p),
      MS (fun ~ok ~ko p state -> match p with Const_cs x -> ok x state | Proj_cs p -> ok (GlobRef.ConstRef (get_projection_constant (get_global_env state) p)) state | _ -> ko state));
    K("cs-prod","",N,
      B Prod_cs,
      M (fun ~ok ~ko -> function Prod_cs -> ok | _ -> ko ()));
    K("cs-default","",N,
      B Default_cs,
      M (fun ~ok ~ko -> function Default_cs -> ok | _ -> ko ()));
    K("cs-sort","",CA(sort,N),build_of_sort,match_of_sort)
  ]
}

let cs_instance = let open Conv in let open API.AlgebraicData in let open Structures.CSTable in declare {
  ty = TyName "cs-instance";
  doc = "Canonical Structure instances: (cs-instance Proj ValPat Inst)";
  pp = (fun fmt { solution } -> Format.fprintf fmt "@[%a@]" Pp.pp_with ((Printer.pr_global solution)));
  constructors = [
    K("cs-instance","",A(gref,CA(cs_pattern,A(gref,N))),
      B (fun p v i -> assert false),
      M (fun ~ok ~ko { solution; value; projection } -> ok projection value solution))
  ]
}


[%%if coq = "9.0" || coq = "9.1"]
let cs_entries_for_proj env p =
  Structures.CSTable.entries_for ~projection:p

let arguments_names env c =
  Arguments_renaming.arguments_names c

let find_arguments_scope env c =
  CNotation.find_arguments_scope c
[%%else]
let cs_entries_for_proj env p =
  Structures.CSTable.entries_for env ~projection:p

let arguments_names env c =
  Arguments_renaming.arguments_names env c

let find_arguments_scope env c =
  CNotation.find_arguments_scope env c
[%%endif]

[%%if coq = "9.0" || coq= "9.1" || coq= "9.2" || coq= "9.3"]
let find_arguments_scope env gref =
  List.map (List.map (fun sc -> Constrexpr.DelimOnlyTmpScope, sc))
    (find_arguments_scope env gref)
[%%endif]

[%%if coq = "9.0" || coq= "9.1" || coq= "9.2" || coq= "9.3"]
let declare_arguments_scope local gref scopes =
  let scopes = scopes |> List.map (List.map (fun (_, k) ->
    try ignore (CNotation.find_scope k); k
    with CErrors.UserError _ -> CNotation.find_delimiters_scope k)) in
  CNotation.declare_arguments_scope local gref scopes
[%%else]
let declare_arguments_scope local gref scopes =
  let tr (d, sc) = match d with
    | Shallow -> Constrexpr.DelimOnlyTmpScope, sc
    | Deep -> Constrexpr.DelimUnboundedScope, sc in
  let scopes = scopes |> List.map (List.map (fun dk ->
    let d, k as dk = tr dk in
    try ignore (CNotation.find_scope k); dk
    with CErrors.UserError _ -> d, CNotation.find_delimiters_scope k)) in
  CNotation.declare_arguments_scope local gref scopes
[%%endif]

[%%if coq = "9.0" || coq= "9.1" || coq= "9.2" || coq= "9.3"]
let empty_subscopes = [], []
[%%else]
let empty_subscopes = []
[%%endif]

type type_class_instance = {
  implementation : GlobRef.t;
  priority : int;
}

[%%if coq = "9.0" || coq = "9.1"]
let tc_is_class env gr =
  Typeclasses.is_class gr
[%%else]
let tc_is_class env gr =
  Typeclasses.is_class env gr
[%%endif]

let tc_instance = let open Conv in let open API.AlgebraicData in declare {
  ty = TyName "tc-instance";
  doc = "Type class instance with priority";
  pp = (fun fmt _ -> Format.fprintf fmt "<todo>");
  constructors = [
    K("tc-instance","",A(gref,A(int,N)),
      B (fun implementation priority -> { implementation; priority }),
      M (fun ~ok ~ko { implementation; priority } -> ok implementation priority));
  ]
} |> CConv.(!<)

let get_instance_prio env class_gr inst_gr =
  let exception STOP in
  (* db contains the hints stored in the typeclassses_db *)
  let db = Hints.searchtable_map Class_tactics.typeclasses_db in
  (* full_hint is the **list** of hints for a typeclass *)
  let full_hint = ref None in
  (try
    (* since we have not a "find" API in Hints.Hint_db to get the value associated to a class gref
       we iterate over the list until finding the wanted result *)
       (* complexity: O(N) where N is the number of typeclasses *)
    Hints.Hint_db.iter (fun gro _ fh ->
      Option.iter (fun gr ->
      if Environ.QGlobRef.equal env gr class_gr then
      (full_hint := Some fh; raise STOP)) gro) db;
  with STOP -> ());
  match !full_hint with
  (* None means that we cannot find the class gref in the db *)
  | None -> err Pp.(str"Cannot find the gref" ++ GlobRef.print class_gr ++ str" in typeclass_instances: is it a valid typeclass?")
  | Some full_hint ->
    let same_inst e =
      match Hints.FullHint.name e with
      | Some hint_name when Environ.QGlobRef.equal env hint_name inst_gr -> Some (Hints.FullHint.priority e)
      | _ -> None
    in
    (* We look in the list of hint for the one associated to inst_gr, if it does not exists: error *)
    (* complexity: O(N) where N is the number of instances of class_gr *)
    match List.find_map same_inst full_hint with
    | None -> err Pp.(str"Cannot find the priority of " ++ GlobRef.print inst_gr ++
                    str": either it is not an instance of " ++ GlobRef.print class_gr ++
                    str" or it is not stored as a hint in typeclasses_instances")
    | Some e -> e

let get_instance env class_gr inst_gr : type_class_instance =
  let priority = get_instance_prio env class_gr inst_gr in
  { implementation = inst_gr; priority }

let warning_tc_hints = CWarnings.create ~name:"elpi.TC.hints" ~category:elpi_cat Pp.str

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2"]
let hints_map_all env ~secvars tc db =
  Hints.Hint_db.map_all ~secvars tc db
[%%else]
let hints_map_all env ~secvars tc db =
  Hints.Hint_db.map_all env ~secvars tc db
[%%endif]

let get_instances (env: Environ.env) (sigma: Evd.evar_map) tc : type_class_instance list =
  let hint_db = Hints.searchtable_map "typeclass_instances" in
  let secvars : Names.Id.Pred.t = Names.Id.Pred.full in
  let full_hints = hints_map_all env ~secvars:secvars tc hint_db in
  (* let hint_asts = List.map Hints.FullHint.repr full_hints in  *)
  let hints = List.filter_map (fun (e : Hints.FullHint.t) -> match Hints.FullHint.repr e with
    | Hints.Res_pf a | ERes_pf a | Give_exact a -> Some a (* Respectively Hint Apply | EApply | Exact *)
    | Extern _ ->
      warning_tc_hints (Printf.sprintf "There is an hint extern in the typeclass db: \n%s" (Pp.string_of_ppcmds @@ Hints.FullHint.print env sigma e));
      None
    | Res_pf_THEN_trivial_fail _ -> (* Hint Immediate *)
      warning_tc_hints (Printf.sprintf "There is an hint immediate in the typeclass db: \n%s" (Pp.string_of_ppcmds @@ Hints.FullHint.print env sigma e));
      None
    | Unfold_nth _ ->
      warning_tc_hints (Printf.sprintf "There is an hint unfold in the typeclass db: \n%s" (Pp.string_of_ppcmds @@ Hints.FullHint.print env sigma e));
      None) full_hints in
  let constrs = List.map (fun a -> Hints.hint_as_term a |> snd) hints in
  (* Printer.pr_global tc |> Pp.string_of_ppcmds |> Printf.printf "%s\n"; *)
  let instances_grefs = List.filter_map (fun e ->
    match EConstr.kind sigma e with
    | Constr.Ind (a, _) -> Some (Names.GlobRef.IndRef a)
    | Constr.Const (a, _) -> Some (Names.GlobRef.ConstRef a)
    | Constr.Construct (a, _) -> Some (Names.GlobRef.ConstructRef a)
    | _ -> None) constrs in
  List.map (get_instance env tc) instances_grefs

let set_accumulate_to_db_interp, get_accumulate_to_db_interp =
  let f = ref (fun ~loc:_ _ -> assert false) in
  (fun x -> f := x),
  (fun () -> !f)

let is_global_level env u =
  let set = Univ.Level.Set.singleton u in
  match UGraph.check_declared_universes (Environ.universes env) set with
  | Ok () -> true
  | Error _ -> false

module CDSet = Set.Make(API.RawOpaqueData)
module CDMap = Map.Make(API.RawOpaqueData)

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2" || coq = "9.3"]
let normalize_clause_univs ~depth:_ _state clause = clause
let mentions_unif_levels _ = false
[%%else]
(* Unification levels are only meaningful in the evar map of the current
   command, while the clause outlives it. Those defined to global levels (e.g.
   by a declaration) are replaced by them, the others are abstracted by
   [preprocess_clause]. *)
let normalize_clause_univs ~depth state clause =
  let uctx = Evd.ustate (get_sigma state) in
  let embed ~depth conv x = let _, t, _ = conv.API.Conversion.embed ~depth state x in t in
  let rec map ~depth t =
    match E.look ~depth t with
    | E.CData c when isuniv c -> embed ~depth univ (UState.nf_universe uctx (univout c))
    | E.CData c when isuinstance c ->
        let qs, us = UVars.Instance.to_array (uinstanceout c) in
        embed ~depth uinstance (UVars.Instance.of_array (qs, Array.map (UState.nf_level uctx) us))
    | E.CData c when islevel c -> embed ~depth universe_level_variable (UState.nf_level uctx (levelout c))
    | E.App(c,x,xs) -> E.mkApp c (map ~depth x) (List.map (map ~depth) xs)
    | E.Cons(x,xs) -> E.mkCons (map ~depth x) (map ~depth xs)
    | E.Lam x -> E.mkLam (map ~depth:(depth+1) x)
    | E.Builtin(c,xs) -> E.mkBuiltin c (List.map (map ~depth) xs)
    | E.UnifVar _ | E.Const _ | E.Nil | E.CData _ -> t
  in
  map ~depth clause

let mentions_unif_levels c =
  if isuinstance c then Array.exists Univ.Level.is_unif (snd (UVars.Instance.to_array (uinstanceout c)))
  else islevel c && Univ.Level.is_unif (levelout c)
[%%endif]

(* The data of the clause that are abstracted: universes that are non-global
   levels, and universe instances and level variables that mention unification
   levels *)
let cdata_to_abstract ~depth t =
  let env = Global.env () in
  let is_global u =
    match Univ.Universe.level u with
    | None -> true
    | Some l -> is_global_level env l in
  let rec aux ~depth acc t =
    match E.look ~depth t with
    | E.CData c when isuniv c ->
        let u = univout c in
        if is_global u then acc
        else
          begin match Univ.Universe.level u with
          | None ->
            err Pp.(strbrk "The hypothetical clause contains terms of type univ which are not global, you should abstract them out or replace them by global ones: " ++
              Univ.Universe.pr UnivNames.pr_level_with_global_universes u)
          | _ -> CDSet.add c acc
          end
    | E.CData c when mentions_unif_levels c -> CDSet.add c acc
    | x -> Rocq_elpi_utils.fold_elpi_term aux acc ~depth x
  in
  aux ~depth CDSet.empty t

let preprocess_clause ~depth state clause =
  let clause = normalize_clause_univs ~depth state clause in
  let to_abstract = cdata_to_abstract ~depth clause in
  let to_abstract_no = CDSet.cardinal to_abstract in
  let rec subst ~depth m t =
    match E.look ~depth t with
    | E.CData c ->
        begin try E.mkBound (CDMap.find c m)
        with Not_found -> t end
    | E.App(c,x,xs) ->
        E.mkApp c (subst ~depth m x) (List.map (subst ~depth m) xs)
    | E.Cons(x,xs) ->
        E.mkCons (subst ~depth m x) (subst ~depth m xs)
    | E.Lam x ->
        E.mkLam (subst ~depth:(depth+1) m x)
    | E.Builtin(c,xs) ->
        E.mkBuiltin c (List.map (subst ~depth m) xs)
    | E.UnifVar _ -> CErrors.user_err Pp.(str"The clause being accumulated contains unification variables, this is forbidden. You must quantify them out using 'pi'.")
    | E.Const _ | E.Nil -> t
    in
  let clause =
    let rec bind d map = function
     | [] ->
         subst ~depth:d map
           (API.Utils.move ~from:depth ~to_:(depth + to_abstract_no) clause)
     | c :: cs ->
       E.mkBuiltin E.Pi [E.mkLam (*   pi x\  *)
           (bind (d+1) (CDMap.add c d map) cs)]
     in
       bind depth CDMap.empty (CDSet.elements to_abstract)
  in
  let vars = collect_term_variables ~depth clause in
  vars, clause

let argument_mode = let open Conv in let open API.AlgebraicData in declare {
  ty = TyName "argument_mode";
  doc = "Specify if a predicate argument is in input or output mode";
  pp = (fun fmt _ -> Format.fprintf fmt "<todo>");
  constructors = [
    K("in","",N,
        B `Input,
        M (fun ~ok ~ko -> function `Input -> ok | _ -> ko ()));
    K("out","",N,
        B `Output,
        M (fun ~ok ~ko -> function `Output -> ok | _ -> ko ()));
  ]
} |> CConv.(!<)


let set_accumulate_text_to_db_interp, get_accumulate_text_to_db_interp =
  let f = ref (fun ~loc:_ _ _ _ -> assert false) in
  (fun x -> f := x),
  (fun () -> !f)


let class_ = let open Conv in let open API.AlgebraicData in let open Coercionops in declare {
  ty = TyName "class";
  doc = "Node of the coercion graph";
  pp = (fun fmt _ -> Format.fprintf fmt "<todo>");
  constructors = [
   K("funclass","",N,
     B CL_FUN,
     M (fun ~ok ~ko -> function Coercionops.CL_FUN -> ok | _ -> ko ()));
   K("sortclass","",N,
     B CL_SORT,
     M (fun ~ok ~ko -> function CL_SORT -> ok | _ -> ko ()));
   K("grefclass","",A(gref,N),
     B ComCoercion.class_of_global,
     MS (fun ~ok ~ko p state -> match p with
     | CL_SECVAR v -> ok (GlobRef.VarRef v) state
     | CL_CONST c -> ok (GlobRef.ConstRef c) state
     | CL_IND i -> ok (GlobRef.IndRef i) state
     | CL_PROJ p -> ok (GlobRef.ConstRef (get_projection_constant (get_global_env state) p)) state
     | _ -> ko state))
]
} |> CConv.(!<)

let src_class_of_class env = function
  | (Coercionops.CL_FUN | Coercionops.CL_SORT) -> CErrors.anomaly Pp.(str "src_class_of_class on a non source coercion class")
  | Coercionops.CL_SECVAR v -> GlobRef.VarRef v
  | Coercionops.CL_CONST c -> GlobRef.ConstRef c
  | Coercionops.CL_IND i -> GlobRef.IndRef i
  | Coercionops.CL_PROJ p -> GlobRef.ConstRef (get_projection_constant env p)

(* coercion is also a constructor of field-attribute *)
let coercion = let open Conv in let open API.AlgebraicData in declare ~variant:"rocq.1" {
  ty = TyName "coercion";
  doc = "Edge of the coercion graph";
  pp = (fun fmt _ -> Format.fprintf fmt "<todo>");
  constructors =  [
    K("coercion","ref, nparams, src, tgt", A(gref,A(B.unspec int,A(B.unspec gref,A(B.unspec class_,N)))),
      B (fun t np src tgt -> t,np,src,tgt),
      M (fun ~ok ~ko:_ -> function (t,np,src,tgt) -> ok t np src tgt))
  ]
} |> CConv.(!<)


let implicit_kind_of_status = function
  | None -> Glob_term.Explicit
  | Some imp ->
      if imp.Impargs.impl_max then Glob_term.MaxImplicit else Glob_term.NonMaxImplicit


let simplification_strategy = let open API.AlgebraicData in let open Reductionops.ReductionBehaviour in declare {
  ty = Conv.TyName "simplification_strategy";
  doc = "Strategy for simplification tactics";
  pp = (fun fmt (x : t) -> Format.fprintf fmt "TODO");
  constructors = [
    K ("never", "Arguments foo : simpl never",N,
      B NeverUnfold,
      M (fun ~ok ~ko -> function NeverUnfold -> ok | _ -> ko ()));
    K("when","Arguments foo .. / .. ! ..",A(B.list B.int, A(B.option B.int, N)),
      B (fun recargs nargs -> UnfoldWhen { recargs; nargs }),
      M (fun ~ok ~ko -> function UnfoldWhen { recargs; nargs } -> ok recargs nargs | _ -> ko ()));
    K("when-nomatch","Arguments foo .. / .. ! .. : simpl nomatch",A(B.list B.int, A(B.option B.int, N)),
      B (fun recargs nargs -> UnfoldWhenNoMatch { recargs; nargs }),
      M (fun ~ok ~ko -> function UnfoldWhenNoMatch { recargs; nargs } -> ok recargs nargs | _ -> ko ()));
  ]
} |> CConv.(!<)

let conversion_strategy = let open API.AlgebraicData in let open Conv_oracle in declare {
  ty = Conv.TyName "conversion_strategy";
  doc = "Strategy for conversion test\nexpand < ... < level -1 < level 0 < level 1 < ... < opaque";
  pp = (fun fmt (x : level) -> Pp.pp_with fmt (pr_level x));
  constructors = [
    K ("opaque", "",N,
      B Opaque,
      M (fun ~ok ~ko -> function Opaque -> ok | _ -> ko ()));
    K("expand","",N,
      B Expand,
      M (fun ~ok ~ko -> function Expand -> ok | _ -> ko ()));
    K("level","default is 0, aka transparent",A(B.int,N),
      B (fun x -> Level x),
      M (fun ~ok ~ko -> function Level x -> ok x | _ -> ko ()));
  ]
} |> CConv.(!<)

let reduction_kind = let open API.AlgebraicData in let open RedFlags in declare {
  ty = Conv.TyName "coq.redflag";
  doc = "Flags for lazy, cbv, ... reductions";
  pp = (fun fmt (x : red_kind) -> Format.fprintf fmt "TODO");
  constructors = [
    K ("coq.redflags.beta", "",N,
      B fBETA,
      M (fun ~ok ~ko x -> if x = fBETA then ok else ko ()));
    K ("coq.redflags.delta", "if set then coq.redflags.const disables unfolding",N,
      B fDELTA,
      M (fun ~ok ~ko x -> if x = fDELTA then ok else ko ()));
    K ("coq.redflags.match", "",N,
      B fMATCH,
      M (fun ~ok ~ko x -> if x = fMATCH then ok else ko ()));
    K ("coq.redflags.fix", "",N,
      B fFIX,
      M (fun ~ok ~ko x -> if x = fFIX then ok else ko ()));
    K ("coq.redflags.cofix", "",N,
      B fCOFIX,
      M (fun ~ok ~ko x -> if x = fCOFIX then ok else ko ()));
    K ("coq.redflags.zeta", "",N,
      B fZETA,
      M (fun ~ok ~ko x -> if x = fZETA then ok else ko ()));
    K("coq.redflags.const","enable/disable unfolding",A(constant,N),
      B (function Constant x -> fCONST x | Variable x -> fVAR x),
      M (fun ~ok ~ko x -> nYI "readback for coq.redflags.const"));
    K("coq.redflags.proj","enable/disable unfolding",A(projection,N),
      B (function x -> fPROJ @@ Projection.repr x),
      M (fun ~ok ~ko x -> nYI "readback for coq.redflags.proj"));
  ]
} |> CConv.(!<)


let module_item = let open API.AlgebraicData in declare {
  ty = Conv.TyName "module-item";
  doc = "Contents of a module";
  pp = (fun fmt a -> Format.fprintf fmt "TODO");
  constructors = [
    K("submodule","",A(modpath,C(CConv.(!>>) B.list,N)),
      B (fun s l -> Module(s,l) ),
      M (fun ~ok ~ko -> function Module(s,l) -> ok s l | _ -> ko ()));
    K("module-type","",A(modtypath,N),
      B (fun s -> ModuleType s),
      M (fun ~ok ~ko -> function ModuleType s -> ok s | _ -> ko ()));
    K("gref","",A(gref,N),
      B (fun s -> Gref s),
      M (fun ~ok ~ko -> function Gref x -> ok x | _ -> ko ()));
    K("module-functor","",A(modpath,A(B.list modtypath,N)),
      B (fun s a -> Functor(s,a)),
      M (fun ~ok ~ko -> function Functor(s,a) -> ok s a | _ -> ko ()));
    K("module-type-functor","",A(modtypath,A(B.list modtypath,N)),
      B (fun s a -> FunctorType(s,a)),
      M (fun ~ok ~ko -> function FunctorType(s,a) -> ok s a | _ -> ko ()));
  ]
} |> CConv.(!<)


let warning = CWarnings.create ~name:"lib" ~category:elpi_cat Pp.str

let keep x = (x = Pred.Keep)

let if_keep x f =
  match x with
  | Pred.Discard -> None
  | Pred.Keep -> Some (f ())

let _if_keep_acc x state f =
  match x with
  | Pred.Discard -> state, None
  | Pred.Keep ->
       let state, x = f state in
       state, Some x

let gr2id state gr =
  let open GlobRef in
  match gr with
  | VarRef v ->
      (Id.to_string v)
  | ConstRef c ->
      (Id.to_string (Label.to_id (Constant.label c)))
  | IndRef (i,j) ->
      let open Declarations in
      let env = get_global_env state in
      let { mind_packets } = Environ.lookup_mind i env in
      (Id.to_string (mind_packets.(j).mind_typename))
  | ConstructRef ((i,k),j) ->
      let open Declarations in
      let env = get_global_env state in
      let { mind_packets } = Environ.lookup_mind i env in
      (Id.to_string (mind_packets.(k).mind_consnames.(j-1)))

let ppbox = let open Conv in let open Pp in let open API.AlgebraicData in declare {
  ty = TyName "coq.pp.box";
  doc = {|Coq box types for pretty printing:
- Vertical block: each break leads to a new line
- Horizontal block: no line breaking
- Horizontal-vertical block: same as Vertical block, except if this block
  is small enough to fit on a single line in which case it is the same
  as a Horizontal block
- Horizontal or Vertical block: breaks lead to new line only when
  necessary to print the content of the block (the contents flow
  inside the box)|};
  pp = (fun fmt _ -> Format.fprintf fmt "<todo>");
  constructors = [
    K("coq.pp.v","",A(B.int,N),
        B (fun i -> Pp_vbox i),
        M (fun ~ok ~ko -> function Pp_vbox i -> ok i | _ -> ko ()));
    K("coq.pp.h","",N,
        B Pp_hbox,
        M (fun ~ok ~ko -> function Pp_hbox -> ok | _ -> ko ()));
    K("coq.pp.hv","",A(B.int,N),
        B (fun i -> Pp_hvbox i),
        M (fun ~ok ~ko -> function Pp_hvbox i -> ok i | _ -> ko ()));
    K("coq.pp.hov","",A(B.int,N),
        B (fun i -> Pp_hovbox i),
        M (fun ~ok ~ko -> function Pp_hovbox i -> ok i | _ -> ko ()));
 ]
} |> CConv.(!<)

let ppboxes = let open Conv in let open Pp in let open API.AlgebraicData in declare {
  ty = TyName "coq.pp";
  doc = {|Coq box model for pretty printing. Items:
- empty
- spc: a spacem, also a breaking hint
- str: a non breakable string
- brk L I: a breaking hint of a given length L contributing I spaces to
  indentation when taken
- glue: puts things together
- box B: a box with automatic line breaking according to B
- comment: embedded \\n are turned into nl (see below)
- tag: ignored
- nl: break the line (should not be used)|};
  pp = (fun fmt _ -> Format.fprintf fmt "<todo>");
  constructors = [
    K("coq.pp.empty","",N,
        B Ppcmd_empty,
        M (fun ~ok ~ko -> function Ppcmd_empty -> ok | _ -> ko ()));
    K("coq.pp.spc","",N,
        B (Ppcmd_print_break(1,0)),
        M (fun ~ok ~ko -> function Ppcmd_print_break(1,0) -> ok | _ -> ko ()));
    K("coq.pp.str","",A(B.string,N),
        B (fun s -> Ppcmd_string s),
        M (fun ~ok ~ko -> function Ppcmd_string s -> ok s | _ -> ko ()));
    K("coq.pp.brk","",A(B.int,A(B.int,N)),
        B (fun i j -> Ppcmd_print_break(i,j)),
        M (fun ~ok ~ko -> function Ppcmd_print_break(i,j) -> ok i j | _ -> ko ()));
    K("coq.pp.glue","",C((fun pp -> CConv.(!>>) B.list pp),N),
        B (fun l -> Ppcmd_glue (List.map Pp.unrepr l)),
        M (fun ~ok ~ko -> function Ppcmd_glue l -> ok (List.map Pp.repr l) | _ -> ko ()));
    K("coq.pp.box","",A(ppbox,C((fun pp -> CConv.(!>>) B.list pp),N)),
        B (fun b l -> Ppcmd_box(b,Pp.unrepr @@ Ppcmd_glue (List.map Pp.unrepr l))),
        M (fun ~ok ~ko -> function
          | Ppcmd_box(b,x) ->
            begin match Pp.repr x with
            | Ppcmd_glue l -> ok b (List.map Pp.repr l)
            | x -> ok b [x]
            end
          | _ -> ko ()));
    K("coq.pp.comment","",A(B.list B.string,N),
        B (fun l -> Ppcmd_comment l),
        M (fun ~ok ~ko -> function Ppcmd_comment l -> ok l | _ -> ko ()));
    K("coq.pp.tag","",A(B.string,S N),
        B (fun b x -> Ppcmd_tag(b,Pp.unrepr x)),
        M (fun ~ok ~ko -> function Ppcmd_tag(b,x) -> ok b (Pp.repr x) | _ -> ko ()));
    K("coq.pp.nl","",N,
        B Ppcmd_force_newline,
        M (fun ~ok ~ko -> function Ppcmd_force_newline -> ok | _ -> ko ()));
  ]
} |> CConv.(!<)

let warn_deprecated_add_axiom =
  CWarnings.create
    ~name:"elpi.add-const-for-axiom-or-sectionvar"
    ~category:elpi_depr_cat
    Pp.(fun () ->
         strbrk ("elpi: Using coq.env.add-const for declaring axioms or " ^
           "section variables is deprecated. Use coq.env.add-axiom or " ^
           "coq.env.add-section-variable instead"))

let comAssumption_declare_variable coe ~kind ty ~univs ~impargs impl ~name =
  ComAssumption.declare_variable ~coe ~kind ty ~univs ~impargs ~impl ~name:name.CAst.v
[%%if coq = "9.0"]
let comAssumption_declare_axiom coe ~local ~kind ~univs ~impargs ~inline ~name ty =
  ComAssumption.declare_axiom ~coe ~local ~kind ~univs ~impargs ~inline ~name:name.CAst.v ty
let declare_mutual_inductive_with_eliminations ~primitive_expected ~default_dep_elim x y z =
  DeclareInd.declare_mutual_inductive_with_eliminations ~primitive_expected ~default_dep_elim x y z
[%%elif coq = "9.1" || coq = "9.2" || coq = "9.3"]
let comAssumption_declare_axiom coe ~local ~kind ~univs ~impargs ~inline ~name ty =
  ComAssumption.declare_axiom ~coe ~local ~kind ~univs ~impargs ~inline ~name ty
let declare_mutual_inductive_with_eliminations ~primitive_expected ~default_dep_elim x y z =
  DeclareInd.declare_mutual_inductive_with_eliminations ~default_dep_elim x y z
[%%else]
let comAssumption_declare_axiom coe ~local ~kind ~univs ~impargs ~inline ~name ty =
  ComAssumption.declare_axiom ~coe ~local ~kind ~univs ~impargs ~inline ~name ty
let declare_mutual_inductive_with_eliminations ~primitive_expected ~default_dep_elim x y z =
  let poly = match x.Entries.mind_entry_universes with
  | Entries.Polymorphic_ind_entry _ -> PolyFlags.of_univ_poly true
  | Entries.Monomorphic_ind_entry | Entries.Template_ind_entry _ -> PolyFlags.default
  in
  DeclareInd.declare_mutual_inductive_with_eliminations ~default_dep_elim ~poly x y z
[%%endif]

let cinfo_make _ _ _using =
  Declare.CInfo.make
let eval_of_constant c =
  match c with
  | Variable v -> Evaluable.EvalVarRef v
  | Constant c ->
      match Structures.PrimitiveProjections.find_opt c with
      | None -> Evaluable.EvalConstRef c
      | Some p -> Evaluable.EvalProjectionRef p
let eval_to_oeval = Evaluable.to_kevaluable
let mkCLocalAssum x y z = Constrexpr.CLocalAssum(x,None,y,z)
let pattern_of_glob_constr env g = Patternops.pattern_of_glob_constr env g

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2" || coq = "9.3"]
let get_entry_context = function
| UState.Monomorphic_entry x, _ -> x
| _ -> Univ.ContextSet.empty
let demote_entry _ sigma = sigma
let declare_definition_full ~cinfo ~info ~opaque ~body ?using sigma =
  let kn, uctx = Declare.declare_definition_full ~cinfo ~info ~opaque ~body ?using sigma in
  kn, uctx, (fun sigma -> sigma)
[%%else]
let get_entry_context = function
| UState.Monomorphic_entry (x, _), _ -> x
| _ -> Univ.ContextSet.empty
(* The unification levels of a monomorphic declaration were replaced by global
   levels: record their equalities in the [sigma] of further declarations *)
let demote_entry (entry, _) sigma =
  Evd.set_ustate sigma (UState.demote_global_univ_entry entry (Evd.ustate sigma))
(* [declare_definition_full] returns the universes of the declaration, which
   [demote_entry] records in the universe state *)
let declare_definition_full ~cinfo ~info ~opaque ~body ?using sigma =
  let kn, univs = Declare.declare_definition_full ~cinfo ~info ~opaque ~body ?using sigma in
  kn, Univ.ContextSet.empty, demote_entry (univs, ())
[%%endif]

[%%if coq = "9.0" || coq = "9.1"]
let make_polyflags poly cumul = poly
[%%else]
let make_polyflags poly cumul =
  PolyFlags.make ~univ_poly:poly ~cumulative:cumul ~collapse_sort_variables:true
[%%endif]

let declare_definition using ~cinfo ~info ~opaque ~body sigma =
  let using = Option.map Proof_using.using_from_string using in
  declare_definition_full ~cinfo ~info ~opaque ~body ?using sigma

let warns_of_options options = options.user_warns |> Option.map UserWarn.with_empty_qf

let add_axiom_or_variable api id ty local_bkind options state =
  let state, poly, cumul, udecl, _ = poly_cumul_udecl_variance_of_options state options in
  let used = universes_of_term state ty in
  let sigma = restricted_sigma_of used state in
  if cumul then
    err Pp.(str api ++ str": unsupported attribute @udecl-cumul! or @univpoly-cumul!");
  if poly && Option.has_some local_bkind then
    err Pp.(str api ++ str": section variables cannot be universe polymorphic");
  let univs = check_univ_decl (Evd.ustate sigma) udecl ~poly:(make_polyflags poly cumul) in
  let kind = Decls.Logical in
  let impargs = [] in
  let loc = to_coq_loc @@ State.get Rocq_elpi_builtins_synterp.invocation_site_loc state in
  let id = Id.of_string id in
  let name = CAst.(make ~loc id) in
  if not (is_ground sigma ty) then
    err Pp.(str"coq.env.add-const: the type must be ground. Did you forge to call coq.typecheck-indt-decl?");
  let gr, _ =
    match local_bkind with
    | Some implicit_kind -> begin
        Dumpglob.dump_definition name true "var";
        comAssumption_declare_variable Vernacexpr.NoCoercion ~kind (EConstr.to_constr sigma ty) ~univs ~impargs implicit_kind ~name
      end
    | None -> begin
      Dumpglob.dump_definition name false "ax";
      comAssumption_declare_axiom Vernacexpr.NoCoercion ~local:Locality.ImportDefaultBehavior ~kind (EConstr.to_constr sigma ty)
        ~univs ~impargs ~inline:options.inline ~name
      end
  in
  let ucsts = get_entry_context univs in
  gr, ucsts, demote_entry univs
  ;;

type tac_abbrev = {
  abbrev_name : qualified_name;
  tac_name : qualified_name;
  tac_fixed_args : Rocq_elpi_arg_HOAS.Tac.glob list;
}

type ('a,'d) gbpmp = Gbpmp : ('d, _, 'b, Loc.t -> 'd) Procq.Rule.t * ('a -> 'b) -> ('a,'d) gbpmp

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2" || coq = "9.3"]
let exact_ident x = Tok.PIDENT (Some x)
[%%else]
let exact_ident x = Tok.PIDENT (Exact x)
[%%endif]

let rec gbpmp f = function
  | [x] -> Gbpmp (Procq.Rule.next Procq.Rule.stop (Procq.Symbol.token (exact_ident x)), (fun a _ -> f a))
  | x :: xs ->
      let Gbpmp (r, f) = gbpmp f xs in
      Gbpmp (Procq.Rule.next r (Procq.Symbol.token (Tok.PFIELD (Some x))), (fun a _ -> f a))
  | [] -> assert false

[%%if coq = "9.0"]
let wit_ltac_in_term = Ltac_plugin.Tacarg.wit_tactic
[%%else]
let wit_ltac_in_term = Ltac_plugin.Tacarg.wit_ltac_in_term
[%%endif]

[%%if coq = "9.0" || coq = "9.1"]
let with_hack_synterp f () = f ()

let grammar_extend e ext : unit = Procq.grammar_extend e ext
[%%else]
let with_hack_synterp f () =
  Flags.with_modified_ref Flags.in_synterp_phase (fun _ -> None) f ()

let grammar_extend e ext : unit = Procq.grammar_extend ~ignore_kw:false e ext
[%%endif]

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2"]
let mk_ltac_in_term ?loc tac =
   CAst.make ?loc @@ Constrexpr.CGenarg (Genarg.in_gen (Genarg.rawwit wit_ltac_in_term) tac)
[%%else]
let mk_ltac_in_term ?loc tac =
  CAst.make ?loc @@ Constrexpr.CGenarg (Raw (wit_ltac_in_term, tac))
[%%endif]

let cache_abbrev_for_tac { abbrev_name; tac_name = tacname; tac_fixed_args = more_args } =
  let action args loc =
  let open Ltac_plugin in
  let tac =
    let open Tacexpr in
    let elpi_tac = {
      mltac_plugin = "rocq-elpi.elpi";
      mltac_tactic = "elpi_tac"; } in
    let elpi_tac_entry = {
      mltac_name = elpi_tac;
      mltac_index = 0; } in
    let more_args = more_args |> List.map (function
      | Rocq_elpi_arg_HOAS.Tac.Int _ as t -> t
      | Rocq_elpi_arg_HOAS.Tac.String _ as t -> t
      | Rocq_elpi_arg_HOAS.Tac.Term (t,_) ->
        let eenv = empty_extern_env () in
        let expr = Constrextern.extern_glob_constr eenv t in
        let rec aux () ({ CAst.v } as orig) = match v with
        | Constrexpr.CEvar _ -> CAst.make @@ Constrexpr.CHole(None)
        | _ -> Constrexpr_ops.map_constr_expr_with_binders (fun _ () -> ()) aux () orig in
        Rocq_elpi_arg_HOAS.Tac.Term (aux () expr)
      | _ -> assert false)  in
    let tacname = loc, tacname in
    let tacname = Genarg.in_gen (Genarg.rawwit Rocq_elpi_arg_syntax.wit_qualified_name) tacname in
    let args = args |> List.map (fun (arg,_) -> Rocq_elpi_arg_HOAS.Tac.Term(arg)) in
    let args = Genarg.in_gen (Genarg.rawwit (Genarg.wit_list Rocq_elpi_arg_syntax.wit_elpi_tactic_arg)) (more_args @ args) in
    (TacML (elpi_tac_entry, [TacGeneric(None, tacname); TacGeneric(None, args)])) in
  mk_ltac_in_term (CAst.make tac) in
  let Gbpmp (rule, action) = gbpmp action (List.rev abbrev_name) in
  (* HACK!!! changes the grammar but is called in interp phase *)
  with_hack_synterp (fun () ->
  grammar_extend Procq.Constr.term (Procq.Fresh
    (Gramlib.Gramext.Before "10",
     [ (None, None, [ Procq.Production.make
      (Procq.Rule.next rule (Procq.Symbol.list0 (Procq.Symbol.nterm Procq.Constr.arg)))
      action
    ])])))
    ()

let subst_abbrev_for_tac (subst, { abbrev_name; tac_name; tac_fixed_args }) = {
  abbrev_name;
  tac_name;
  tac_fixed_args = List.map (Rocq_elpi_arg_HOAS.Tac.subst subst) tac_fixed_args
}

let inAbbreviationForTactic : tac_abbrev -> Libobject.obj =
  Libobject.declare_object @@ Libobject.global_object_nodischarge "ELPI-EXPORTED-TAC-ABBREV"
      ~cache:cache_abbrev_for_tac ~subst:(Some subst_abbrev_for_tac)

let cache_tac_abbrev ~code:elpi_qualid ~name:other_qualid = cache_abbrev_for_tac {
  abbrev_name = other_qualid;
  tac_name = elpi_qualid;
  tac_fixed_args = [];
}

let is_available_option name =
  let table = Goptions.get_tables () in
    (* let table = Goptions.get_string_table () in *)
    match Goptions.OptionMap.find_opt name table with
    | Some { Goptions.opt_depr = x; _ }  -> Some (Option.has_some x)
    | None -> None

let goption_set name value =
  let open Goptions in
  match value with
  | BoolValue x -> Goptions.set_bool_option_value name x
  | IntValue x -> Goptions.set_int_option_value name x
  | StringOptValue None -> Goptions.unset_option_value_gen name
  | StringOptValue (Some x) -> Goptions.set_string_option_value name x
  | StringValue _ -> assert false

let cache_goption_declaration (depr,key,value) =
  let open Goptions in
  if is_available_option key <> None then goption_set key value else
  let depr = if depr then Some (Deprecation.make ~note:"elpi" ()) else None in
  match value with
  | BoolValue x ->
      let _ : bool Goptions.getter = Goptions.declare_bool_option_and_ref ~key ~value:x ?depr () in
      ()
  | IntValue x ->
    let _ : int option Goptions.getter = Goptions.declare_intopt_option_and_ref ~stage:Interp ~key ?depr ~value:x () in
    ()
  | StringOptValue x ->
    let _ : string option Goptions.getter = Goptions.declare_stringopt_option_and_ref ~stage:Interp ~key ?depr ~value:x () in
    ()
  | StringValue _ -> assert false

let subst_goption_declaration (_,x) = x

let inGoption : _ -> Libobject.obj =
  Libobject.declare_object @@ Libobject.superglobal_object_nodischarge "ELPI-EXPORTED-GOPTION"
      ~cache:cache_goption_declaration ~subst:(Some subst_goption_declaration)

let mode = let open API.AlgebraicData in let open Hints in declare {
  ty = Conv.TyName "hint-mode";
  doc = "Hint Mode";
  pp = (fun fmt (x : hint_mode) -> Pp.pp_with fmt (pp_hint_mode x));
  constructors = [
    K ("mode-ground", "No Evar",N,
      B ModeInput,
      M (fun ~ok ~ko -> function ModeInput -> ok | _ -> ko ()));
    K("mode-input","No Head Evar",N,
      B ModeNoHeadEvar,
      M (fun ~ok ~ko -> function ModeNoHeadEvar -> ok | _ -> ko ()));
    K("mode-output","Anything",N,
      B ModeOutput,
      M (fun ~ok ~ko -> function ModeOutput -> ok | _ -> ko ()));
  ]
} |> CConv.(!<)

module WMsg = Set.Make(struct
  type t = Loc.t option * string
  let compare = Stdlib.compare
end)

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2" || coq = "9.3"]
module Summary = struct
  type 'a ref = 'a Stdlib.ref
  let ref ~name x = Summary.ref ~name x
  let (!) = (!)
  let (:=) = (:=)
end
[%%else]
module Summary = struct
  type 'a ref = 'a Summary.Ref.t
  let ref ~name x = Summary.ref ~name x
  let (!) = Summary.Ref.get
  let (:=) = Summary.Ref.set
end
[%%endif]

let coq_warning_cache : WMsg.t API.Data.StrMap.t Summary.ref =
  Summary.ref ~name:"elpi-warning-cache" API.Data.StrMap.empty
let coq_warning_cache category name loc txt =
  let open Summary in
  let key = category ^ " " ^ name in
  let msg = loc, txt in
  try
    let s = API.Data.StrMap.find key !coq_warning_cache in
    if WMsg.mem msg s then false
    else
      let s = WMsg.add msg s in
      coq_warning_cache := API.Data.StrMap.add key s !coq_warning_cache;
      true
  with
    Not_found ->
      coq_warning_cache := API.Data.StrMap.add key (WMsg.singleton msg) !coq_warning_cache;
      true

let pp_option_value fmt = function
  | Goptions.IntValue None | Goptions.StringOptValue None -> Format.fprintf fmt "unset"
  | Goptions.IntValue (Some x) -> Format.fprintf fmt "%d" x
  | Goptions.StringOptValue (Some x) -> Format.fprintf fmt "%s" x
  | Goptions.StringValue x -> Format.fprintf fmt "%s" x
  | Goptions.BoolValue x -> Format.fprintf fmt "%b" x

let goption = let open API.AlgebraicData in let open Goptions in declare {
  ty = Conv.TyName "coq.option";
  doc = "Coq option value";
  pp = pp_option_value;
  constructors = [
    K("coq.option.int", "none means unset",A(B.option B.int,N),
      B (fun x -> IntValue x),
      M (fun ~ok ~ko -> function IntValue x -> ok x | _ -> ko ()));
    K("coq.option.string","none means unset",A(B.option B.string,N),
      B (fun x -> StringOptValue x),
      M (fun ~ok ~ko -> function StringOptValue x -> ok x | StringValue x -> ok (Some x) | _ -> ko ()));
    K("coq.option.bool","",A(B.bool,N),
      B (fun x -> BoolValue x),
      M (fun ~ok ~ko -> function BoolValue x -> ok x | _ -> ko ()));
  ]
} |> CConv.(!<)


type scheme_kind =
  | Rect_dep
  | Rec_dep
  | Ind_dep
  | Sind_dep
  | Rect_nodep
  | Rec_nodep
  | Ind_nodep
  | Sind_nodep
  | Case_dep
  | Case_nodep
  | Casep_dep
  | Casep_nodep
  | Sym_internal
  | Sym_involutive
  | Rew_r_dep
  | Rew_dep
  | Rew_fwd_dep
  | Rew_fwd_r_dep
  | Rew_r
  | Rew
  | Congr
  | Beq
  | Dec_bl
  | Dec_lb
  | Eq_dec
  | Other of string

type register =
  | Scheme of GlobRef.t * scheme_kind
  | Rocqlib of string
  | Inline

let string_of_scheme_kind = function
  | Rect_dep -> "rect_dep"
  | Rec_dep -> "rec_dep"
  | Ind_dep -> "ind_dep"
  | Sind_dep -> "sind_dep"
  | Rect_nodep -> "rect_nodep"
  | Rec_nodep -> "rec_nodep"
  | Ind_nodep -> "ind_nodep"
  | Sind_nodep -> "sind_nodep"
  | Case_dep -> "case_dep"
  | Case_nodep -> "case_nodep"
  | Casep_dep -> "casep_dep"
  | Casep_nodep -> "casep_nodep"
  | Sym_internal -> "sym_internal"
  | Sym_involutive -> "sym_involutive"
  | Rew_r_dep -> "rew_r_dep"
  | Rew_dep -> "rew_dep"
  | Rew_fwd_dep -> "rew_fwd_dep"
  | Rew_fwd_r_dep -> "rew_fwd_r_dep"
  | Rew_r -> "rew_r"
  | Rew -> "rew"
  | Congr -> "congr"
  | Beq -> "beq"
  | Dec_bl -> "dec_bl"
  | Dec_lb -> "dec_lb"
  | Eq_dec -> "eq_dec"
  | Other x -> x

let scheme_kind = let open API.AlgebraicData in declare {
  ty = Conv.TyName "coq.register.scheme-kind";
  doc = "Coq scheme kind (currently undocumented in Rocq)";
  pp = (fun fmt k -> Format.fprintf fmt "%s" (string_of_scheme_kind k));
  constructors =
  List.map (fun k ->
    let s = string_of_scheme_kind k in
    K("coq.register.scheme."^s,"",N,B k,M (fun ~ok ~ko x -> if x = k then ok else ko ()))
    ) [ Rect_dep ; Rec_dep ; Ind_dep ; Sind_dep ; Rect_nodep ; Rec_nodep ; Ind_nodep ; Sind_nodep ; Case_dep ; Case_nodep ; Casep_dep ; Casep_nodep ; Sym_internal ; Sym_involutive ; Rew_r_dep ; Rew_dep ; Rew_fwd_dep ; Rew_fwd_r_dep ; Rew_r ; Rew ; Congr ; Beq ; Dec_bl ; Dec_lb ; Eq_dec ] @
   [K("coq.register.scheme.other","",A(B.string,N),B (fun x -> Other x), M (fun ~ok ~ko -> function Other x -> ok x | _ -> ko ()))]
} |> CConv.(!<)

let register = let open API.AlgebraicData in declare {
  ty = Conv.TyName "coq.register";
  doc = "Coq register value";
  pp = (fun fmt _ -> Format.fprintf fmt "<todo>");
  constructors = [
    K("coq.register.inline", "",N,
      B (Inline),
      M (fun ~ok ~ko -> function (Inline) -> ok | _ -> ko ()));
    K("coq.register.lib","",A(B.string,N),
      B (fun y -> Rocqlib(y)),
      M (fun ~ok ~ko -> function (Rocqlib y) -> ok y | _ -> ko ()));
    K("coq.register.scheme","",A(gref,A(scheme_kind,N)),
      B (fun i k -> Scheme(i,k)),
      M (fun ~ok ~ko -> function (Scheme(i,k))-> ok i k | _ -> ko ()));
  ]
} |> CConv.(!<)

let register_ref = Rocqlib.register_ref
let declare_scheme = DeclareScheme.declare_scheme

let find_hint_db s =
  try
    Hints.searchtable_map s
  with Not_found ->
    err Pp.(str "Hint DB not found: " ++ str s)

[%%if coq = "9.0"]
let hint_mode env gr db =
  let modes = Hints.Hint_db.modes db in
  List.map (fun a -> Array.to_list a) @@ GlobRef.Map.find gr modes
[%%else]
let hint_mode env gr db =
  List.map (fun a -> Array.to_list a) @@ Hints.Hint_db.find_mode env gr db
[%%endif]

let hint_db : (string * Hints.Hint_db.t) Conv.t = {
  Conv.ty = B.string.Conv.ty;
  Conv.pp_doc = B.string.Conv.pp_doc;
  Conv.pp = (fun fmt (s,_) -> B.string.Conv.pp fmt s);
  Conv.readback = (fun ~depth x state ->
    let state, x, _ = B.string.Conv.readback ~depth x state in
    state,(x, find_hint_db x),[]);
  embed = (fun ~depth _ _ -> assert false);
  constants = B.string.Conv.constants;
}

let hint_locality (options : options) =
  match options.local with
  | Some true -> Hints.Local
  | Some false -> Hints.SuperGlobal
  | None -> Hints.Export

let hint_locality_doc = {|
- @local! (default is export)
- @global! (discouraged, may become deprecated)|}

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2"]
let explain_incon sigma p =
  UGraph.explain_universe_inconsistency
    (Termops.pr_evd_qvar sigma)
    (Termops.pr_evd_level sigma)
    p
[%%else]
let explain_incon sigma p =
  UGraph.explain_universe_inconsistency
    (Evd.sort_printer sigma)
    p
[%%endif]

let unify_instances_gref gr ui1 ui2 diag env state cmp_constr_universes =
  let open Pred in
  let open Notation in
  let nargs, poly_ctx_size =
    let open Names.GlobRef in
    match gr with
    | VarRef _ -> 0, (0, 0)
    | ConstRef c ->
      let cb = Environ.lookup_constant c env in
      let univs = Declareops.constant_polymorphic_context cb in
      0, UVars.AbstractContext.size univs
    | IndRef ind ->
      let (mib,_ as specif) = Inductive.lookup_mind_specif env ind in
      let univs = Declareops.inductive_polymorphic_context mib in
      Conversion.inductive_cumulativity_arguments (mib,snd ind), UVars.AbstractContext.size univs
    | ConstructRef (ind,kno) ->
      let (mib,_ as specif) =
        Inductive.lookup_mind_specif env ind in
      let univs = Declareops.inductive_polymorphic_context mib in
      Conversion.constructor_cumulativity_arguments (mib,snd ind,kno), UVars.AbstractContext.size univs
  in
  let l1 = UVars.Instance.length ui1 in
  let l2 = UVars.Instance.length ui2 in
  if l1 <> l2 then
    state, !: (B.mkERROR "different universe instance lengths"), []
  else if l1 <> poly_ctx_size then
    let msg =
      Printf.sprintf "global reference %s expects instances of length (%d, %d), got (%d, %d)"
        (Pp.string_of_ppcmds (Printer.pr_global gr)) (fst poly_ctx_size) (snd poly_ctx_size) (fst l1) (snd l1) in
    state, !: (B.mkERROR msg), []
  else
    let t1 = EConstr.mkRef (gr, EConstr.EInstance.make ui1) in
    let t2 = EConstr.mkRef (gr, EConstr.EInstance.make ui2) in
    let sigma = get_sigma state in
    match cmp_constr_universes env sigma ?nargs:(Some nargs) t1 t2 with
    | None -> assert false
    | Some problem_set ->
      try
        let state = add_constraints state problem_set in
        state, !: B.mkOK, []
      with
      | Evd.UniversesDiffer | UState.UniversesDiffer ->
        state, !: (B.mkERROR "UniversesDiffer"), []
      | UGraph.UniverseInconsistency p ->
        match diag with
        | Data B.OK -> raise No_clause
        | _ ->
          let sigma = get_sigma state in
          let msg = explain_incon sigma p in
          state, !: (B.mkERROR (Pp.string_of_ppcmds msg)), []

let gref_set, gref_set_decl = B.ocaml_set_conv ~name:"coq.gref.set" gref (module GRSet)


let grefs_of_term sigma t add_to_acc acc =
  let open GlobRef in
  let open Constr in
  let rec aux acc c =
    match EConstr.kind sigma c with
      | Var x -> add_to_acc (VarRef x) acc
      | Const (c,_) -> add_to_acc (ConstRef c) acc
      | Ind (i,_) -> add_to_acc (IndRef i) acc
      | Construct (k,_) -> add_to_acc (ConstructRef k) acc
      | _ -> EConstr.fold sigma aux acc c
  in
    aux acc t

let dep1 ?inside sigma gr =
  let open GlobRef in
  let modpath_of_gref = function
    | VarRef _ -> Safe_typing.current_modpath (Global.safe_env ())
    | IndRef (i,_) -> MutInd.modpath i
    | ConstructRef ((i,_),_) -> MutInd.modpath i
    | ConstRef c -> Constant.modpath c in
  let add_if_inside =
    match inside with
    | None -> GRSet.add
    | Some modpath -> fun x acc ->
        if ModPath.equal (modpath_of_gref x) modpath
        then GRSet.add x acc
        else acc in
  let add acc t = grefs_of_term sigma (EConstr.of_constr t) add_if_inside acc in
  GRSet.remove gr @@
  match gr with
  | VarRef id ->
      let decl = Environ.lookup_named id (Global.env()) in
      let ty = Context.Named.Declaration.get_type decl in
      let bo = Context.Named.Declaration.get_value decl in
      let l =
        match bo with
        | None -> [ty]
        | Some bo -> [ty; bo] in
      List.fold_left add GRSet.empty l
  | ConstRef cst ->
      let cb = Environ.lookup_constant cst (Global.env()) in
      let ty = cb.Declarations.const_type in
      let bo = Global.body_of_constant_body (Library.indirect_accessor[@warning "-3"]) cb in
      let l =
        match bo with
        | Some (e,_,_) -> [ty; e]
        | None -> [ty] in
      List.fold_left add GRSet.empty l
  | IndRef i | ConstructRef (i,_) ->
      let _, indbody = Global.lookup_inductive i in
      let l = indbody.Declarations.mind_user_lc in
      CArray.fold_left add GRSet.empty l

let universe_level_set, universe_level_set_decl =
  B.ocaml_set_conv ~name:"coq.univ.variable.set" universe_level_variable (module UnivLevelSet)

(* the location set with @located! *)
let located_option (options : options) =
  Option.map Rocq_elpi_utils.to_coq_loc options.located

let coq_print pp msg_f =
  (fun args ~depth options _constraints state ->
     let pp = pp ~depth in
     let loc = located_option options in
     msg_f ?loc Pp.(str (pp2string (P.list ~boxed:true pp " ") args));
     state, (), [])

(*****************************************************************************)
(*****************************************************************************)
(*****************************************************************************)
(*****************************************************************************)
(*****************************************************************************)
(*****************************************************************************)
(*****************************************************************************)
(*****************************************************************************)
(*****************************************************************************)
(*****************************************************************************)
(*****************************************************************************)

let coq_header_builtins =
  let open API.BuiltIn in
  [LPCode
{|% Coq terms as the object language of elpi and basic API to access Coq
% license: GNU Lesser General Public License Version 2.1 or later
% -------------------------------------------------------------------------

% This file is automatically generated from
%  - coq-HOAS.elpi
%  - rocq_elpi_builtin.ml
% and contains the description of the data type of Coq terms and the
% API to access Coq.

|};
  LPCode Rocq_elpi_builtins_arg_HOAS.code;
  MLConstants Rocq_elpi_arg_HOAS.arg_hoas_constants;
  LPCode Rocq_elpi_builtins_HOAS.code;
  MLConstants (Rocq_elpi_arg_HOAS.tacc :: Rocq_elpi_HOAS.hoas_constants);
  MLData Rocq_elpi_HOAS.record_field_att;
  MLData Rocq_elpi_HOAS.coercion_status;

  LPCode {|
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%% builtins %%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%

% This section contains the API to access Coq
% The marker *E* means *experimental*, i.e. use at your own risk, it may change
% substantially or even disappear in future versions.
|};
  ]

let compat_reduction_behavior_set ~local gref strategy =
  Reductionops.ReductionBehaviour.set ~local gref (Some strategy)

let compat_reset_simplification =
  let open API.BuiltIn in
  let open Pred in
  [MLCode(Pred("coq.arguments.reset-simplification",
    In(gref,"GR",
    Full(global,
{|resets the behavior of the simplification tactics.
Also resets the ! and / modifiers for the Arguments command.
Supported attributes:
- @global! (default: false)|})),
  (fun gref ~depth { options } _ -> grab_global_env "coq.arguments.reset-simplification" (fun state ->
     match gref with
     | ConstRef gref ->
       let local = options.local <> Some false in
       Reductionops.ReductionBehaviour.set ~local gref None;
       Univ.ContextSet.empty, state, (), []
     | _ -> err Pp.(str "reset-simplification must be called on constant")))),
  DocAbove)]

type elaboration_directive = Bidirectional of int | ResolveTC of int

let elaboration_directive = let open API.AlgebraicData in declare {
  ty = Conv.TyName "elaboration_directive";
  doc = {|What the elaborator does, while typing the arguments of a function,
once the given number of arguments (including implicit ones) is typed|};
  pp = (fun fmt -> function
    | Bidirectional n -> Format.fprintf fmt "bidirectional %d" n
    | ResolveTC n -> Format.fprintf fmt "resolve-tc %d" n);
  constructors = [
    K("bidirectional","unify with the expected type, Arguments foo .. & ..",A(B.int,N),
      B (fun n -> Bidirectional n),
      M (fun ~ok ~ko -> function Bidirectional n -> ok n | _ -> ko ()));
    K("resolve-tc","solve the pending typeclass constraints, Arguments foo .. ? .. (rocq > 9.3)",A(B.int,N),
      B (fun n -> ResolveTC n),
      M (fun ~ok ~ko -> function ResolveTC n -> ok n | _ -> ko ()));
  ]
} |> CConv.(!<)

(* The order of the directives is the one in which they are run *)
let parse_elaboration_directives l =
  let rec aux last bidi tc = function
    | [] -> bidi, tc
    | (Bidirectional n | ResolveTC n) :: _ when n < last ->
        err Pp.(str "set-elaboration: the positions of the directives must be non-negative and cannot decrease")
    | Bidirectional _ :: _ when Option.has_some bidi ->
        err Pp.(str "set-elaboration: bidirectional may only occur once")
    | ResolveTC _ :: _ when Option.has_some tc ->
        err Pp.(str "set-elaboration: resolve-tc may only occur once")
    | ResolveTC 0 :: _ ->
        err Pp.(str "set-elaboration: resolve-tc cannot be put before the first argument")
    | Bidirectional n :: l -> aux n (Some n) tc l
    | ResolveTC n :: l -> aux n bidi (Some (n, Option.has_some bidi)) l
  in
  aux 0 None None l

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2" || coq = "9.3"]
(* no typeclass triggers and no API to set bidirectionality hints before Rocq 9.4 *)
let get_elaboration_directives env gref =
  match Pretyping.get_bidirectionality_hint env gref with
  | None -> []
  | Some n -> [Bidirectional n]
let set_elaboration_directives ~local:_ _gref _bidi _tc = ()
[%%else]
let get_elaboration_directives env gref =
  let bidi = Option.map (fun n -> Bidirectional n) (Pretyping.get_bidirectionality_hint env gref) in
  let tc = Option.map (fun n -> ResolveTC n) (Pretyping.get_typeclass_trigger env gref) in
  let l = if Pretyping.typeclass_trigger_after_bidi env gref then [bidi; tc] else [tc; bidi] in
  List.filter_map (fun x -> x) l
let set_elaboration_directives ~local gref bidi tc =
  let after_bidi, tc = match tc with
    | None -> false, 0 (* 0 clears the trigger *)
    | Some (n, after_bidi) -> after_bidi, n in
  ComArguments.set_bidirectionality_hint ~section_local:local gref bidi;
  ComArguments.set_typeclass_trigger ~after_bidi ~section_local:local gref tc
[%%endif]

let elaboration_builtins =
  let open API.BuiltIn in
  let open Pred in
  let open Notation in
  [MLData elaboration_directive;

  MLCode(Pred("coq.arguments.elaboration",
    In(gref,"GR",
    Out(list elaboration_directive,"Directives",
    Read (global, {|reads the directives for the elaborator, in the order in which they are run.
See also the & and ? modifiers for the Arguments command.|}))),
  (fun gref _ ~depth { env } _ _ -> !: (get_elaboration_directives env gref))),
  DocAbove);

  MLCode(Pred("coq.arguments.set-elaboration",
    In(gref,"GR",
    In(list elaboration_directive,"Directives",
    Full(global,
{|sets the directives for the elaborator, replacing the existing ones.
Directives are run in the given order, hence positions cannot decrease.
When positions are equal the order matters:
- [bidirectional N, resolve-tc N] is Arguments foo .. & ? ..
- [resolve-tc N, bidirectional N] is Arguments foo .. ? & ..
- [] clears both modifiers.
Each directive can occur at most once.
See also the & and ? modifiers for the Arguments command.
This is a no-op on rocq < 9.4.
Supported attributes:
- @global! (default: false)|}))),
  (fun gref directives ~depth { options } _ -> grab_global_env "coq.arguments.set-elaboration" (fun state ->
     let local = options.local <> Some false in
     let bidi, tc = parse_elaboration_directives directives in
     set_elaboration_directives ~local gref bidi tc;
     Univ.ContextSet.empty, state, (), []))),
  DocAbove)]

[%%if coq = "9.0"]
let declare_projections ind ~kind univs id flags implicits fields =
  Record.Internal.declare_projections ind ~kind univs id flags implicits fields
[%%else]
let declare_projections ind ~kind _ id flags implicits _ =
  Record.Internal.declare_projections ind ~kind ~inhabitant_id:id flags implicits
[%%endif]

[%%if coq = "9.0"]
let apply_proof ~name ~poly env tac pf =
  let (), pv, _, _ = Proofview.apply ~name ~poly env tac pf in
  pv
[%%else]
let apply_proof ~name ~poly env tac pf =
  let (), pv, _, _, _ = Proofview.apply ~name ~poly env tac pf in
  pv
[%%endif]

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2"]
let ltac1closure = Ltac_plugin.Tacinterp.Value.of_closure
[%%else]
let ltac1closure = Ltac_plugin.Tacinterp.Value.closure
[%%endif]

let apply_ltac1 ~depth tac tac_args =
  let open Ltac_plugin in
  let tac =
    match E.look ~depth tac with
    | E.CData s when API.RawOpaqueData.is_string s ->
        let tac_name = API.RawOpaqueData.to_string s in
        let tac_name =
          let q = Libnames.qualid_of_string tac_name in
          try Tacenv.locate_tactic q
          with Not_found ->
            match Tacenv.locate_extended_all_tactic q with
            | [x] -> x
            | _::_::_ -> err Pp.(str"Ltac1 tactic " ++ str tac_name ++ str" is ambiguous, qualify the name")
            | [] -> err Pp.(str"Ltac1 tactic " ++ str tac_name ++ str" not found") in
        let tacref = Locus.ArgArg (Loc.tag @@ tac_name) in
        let tacexpr = Tacexpr.(CAst.make @@ TacArg (TacCall (CAst.make @@ (tacref, [])))) in
        ltac1closure (Tacinterp.default_ist ()) tacexpr
    | E.CData t when Rocq_elpi_arg_HOAS.is_ltac_tactic t ->
        Rocq_elpi_arg_HOAS.to_ltac_tactic t
    | _ -> elpi_type_error ("coq.ltac.call-ltac1: string or ltac1-tactic are expected as the tactic to call")
  in
  Tacinterp.Value.apply tac tac_args

exception TacticFails of Exninfo.iexn

let call_tactic ~depth state ~no_tc proof_context goal tactic =
  let sigma = get_sigma state in
  try
    let sigma, subgoals =
      let open Proofview in let open Notations in
      let focused_tac =
        Unsafe.tclSETGOALS [with_empty_state goal] <*> tactic in
      with_no_tc ~no_tc (fun sigma ->
        let _, pv = init sigma [] in
        let pv =
          let vernac_state = Vernacstate.freeze_full_state () in
          try
            let rc = apply_proof ~name:(Id.of_string "elpi") ~poly:default_polyflags proof_context.env focused_tac pv in
            let pstate = Vernacstate.Stm.pstate (Vernacstate.freeze_full_state ()) in
            let vernac_state = Vernacstate.Stm.set_pstate vernac_state pstate in
            Vernacstate.unfreeze_full_state vernac_state;
            rc
          with e when CErrors.noncritical e ->
            let e = Exninfo.capture e in
            Vernacstate.unfreeze_full_state vernac_state;
            raise (TacticFails e)
        in
        let subgoals, sigma = proofview pv in
        sigma, subgoals)
    sigma in
    Declare.Internal.export_side_effects (Evd.eval_side_effects sigma);
    let state, assignments = set_current_sigma ~depth state sigma in
    Result.Ok (state, subgoals, assignments)
  with TacticFails e -> Result.Error e

[%%if coq = "9.0"]
let section_close_section x =
  let a,b,_,_ = Section.close_section x in
  a, b
[%%elif coq = "9.1"]
let section_close_section x =
  let a,b,_,_,_ = Section.close_section x in
  a, b
[%%else]
let section_close_section x =
  let a,b,_,_ = Section.close_section x in
  a, b
[%%endif]



let coq_misc_builtins =
  let open API.BuiltIn in
  let open Pred in
  let open Notation in
  let open CConv in
  let pp ~depth = P.term depth in
  [
    LPDoc "-- Misc ---------------------------------------------------------";

  MLCode(Pred("coq.info",
    VariadicIn(Rocq_elpi_builtins_synterp.options, !> B.any, "Prints an info message. Supported attributes:\n- @located! (default: none)"),
    coq_print pp Feedback.msg_info
  ),
  DocAbove);

  MLCode(Pred("coq.notice",
    VariadicIn(Rocq_elpi_builtins_synterp.options, !> B.any, "Prints a notice message. Supported attributes:\n- @located! (default: none)"),
    coq_print pp Feedback.msg_notice
  ),
  DocAbove);

  MLCode(Pred("coq.say",
    VariadicIn(Rocq_elpi_builtins_synterp.options, !> B.any, "Prints a notice message. Supported attributes:\n- @located! (default: none)"),
    coq_print pp Feedback.msg_notice
  ),
  DocAbove);

  MLCode(Pred("coq.debug",
    VariadicIn(Rocq_elpi_builtins_synterp.options, !> B.any, "Prints a debug message. Supported attributes:\n- @located! (default: none)"),
    coq_print pp Feedback.msg_debug
  ),
  DocAbove);

  MLCode(Pred("coq.warn",
    VariadicIn(Rocq_elpi_builtins_synterp.options, !> B.any, {|Prints a generic warning message.
Supported attributes:
- @located! (default: none)|}),
  (fun args ~depth options _constraints state ->
     let pp = pp ~depth in
     let loc = located_option options in
     warning ?loc (pp2string (P.list ~boxed:true pp " ") args);
     state, (), []
     )),
  DocAbove);

  MLCode(Pred("coq.warning",
    In(B.string,"Category",
    In(B.string,"Name",
    VariadicIn(Rocq_elpi_builtins_synterp.options, !> B.any, {|
Prints a warning message with a Name and Category which can be used
to silence this warning or turn it into an error. See coqc -w command
line option.
Supported attributes:
- @located! (default: none)|}))),
  (fun category_name name args ~depth options _constraints state ->
     let category = match CWarnings.get_category category_name with
       | There c -> c
       | OtherType -> CErrors.anomaly Pp.(str category_name ++ str "is a warning, not a warning category.")
       | NotThere -> CWarnings.create_category ~from:[elpi_cat] ~name:category_name ()
     in
     let w = match CWarnings.get_warning name with
       | There w -> w
       | OtherType -> CErrors.anomaly Pp.(str name ++ str " is a warning category, not a warning.")
       | NotThere -> CWarnings.create_warning ~from:[category] ~name ()
     in
     let warning = CWarnings.create_in w Pp.str in
     let pp = pp ~depth in
     let loc = located_option options in
     let txt = pp2string (P.list ~boxed:true pp " ") args in
     if coq_warning_cache category_name name loc txt then warning ?loc txt;
     state, (), [])),
  DocAbove);

  MLCode(Pred("coq.error",
    VariadicIn(Rocq_elpi_builtins_synterp.options, !> B.any, {|Prints and *aborts* the program. It is a fatal error for Elpi and Ltac.
Supported attributes:
- @located! (default: none)|}),
  (fun args ~depth (options : options) _constraints _state ->
     let pp = pp ~depth in
     err ?loc:options.located Pp.(str (pp2string (P.list ~boxed:true pp " ") args)))),
  DocAbove);

  MLCode(Pred("coq.diagnostic->loc",
    In(B.diagnostic, "Diagnostic",
    Out(B.option API.BuiltInData.loc, "Loc",
    Out(B.diagnostic, "Diagnostic1",
    Read(unit_ctx, {|If Diagnostic is (error Msg) and Msg starts with a location header,
as in the errors of coq.elaborate-skeleton, eg
  File "./foo.v", line 3, column 4, characters 30-33:
then Loc is (some L), where L is that location, and Diagnostic1 is
Diagnostic without the header. Otherwise Loc is none and Diagnostic1 is
Diagnostic. See also @located!|})))),
    (fun d _ _ ~depth:_ _ _ state ->
      match d with
      | B.ERROR (API.BuiltInPredicate.Data msg) ->
          let loc, msg = parse_loc_header msg in
          (* Rocq keeps the location of an error only if its file (including
             the logical path, that the header does not carry) is the one of
             the command, so we take it from the invocation site *)
          let loc = loc |> Option.map (fun (loc : API.Ast.Loc.t) ->
            let sites = [
              State.get Rocq_elpi_builtins_synterp.invocation_site_loc state;
              State.get Rocq_elpi_builtins_synterp.invocation_site_loc_synterp state ] in
            match List.find_opt (fun (site : API.Ast.Loc.t) -> site.source_name = loc.source_name) sites with
            | Some site -> { loc with client_payload = site.client_payload }
            | None -> loc) in
          !: loc +! (if loc = None then d else B.mkERROR msg)
      | _ -> !: None +! d)),
  DocAbove);

  MLCode(Pred("coq.version",
    Out(B.string, "VersionString",
    Out(int, "Major",
    Out(int, "Minor",
    Out(int, "Patch",
    Easy "Fetches the version of Coq, as a string and as 3 numbers")))),
    (fun _ _ _ _ ~depth:_ ->
      let version = Coq_config.version in
      let major, minor, patch = coq_version_parser version in
      !: version +! major +! minor +! patch)),
  DocAbove);
  ]

let coq_locate_builtins =
  let open API.BuiltIn in
  let open Pred in
  let open Notation in
  [  LPCode {|
% %%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% API for objects belonging to the logic
% %%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%|};
    LPDoc "-- Environment: names -----------------------------------------------";
    LPDoc {|To make the API more precise we use different data types for the names of global objects.
Note: [ctype "bla"] is an opaque data type and by convention it is written [@bla].|};

    MLData constant;
    MLData inductive;
    MLData constructor;
    MLData gref;
    MLData id;
    MLData modpath;
    MLData modtypath;
    MLData Rocq_elpi_builtins_synterp.located;

  MLCode(Pred("coq.locate-all",
    In(id, "Name",
    Out(B.list Rocq_elpi_builtins_synterp.located,  "Located",
    Easy {|finds all possible meanings of a string. Does not fail.|})),
  (fun s _ ~depth ->
    let qualid = Libnames.qualid_of_string s in
    let l = ref [] in
    let add x = l := !l @ [x] in
    begin
      match locate_qualid qualid with
      | Some (`Gref gr) -> add @@ Rocq_elpi_builtins_synterp.LocGref gr
      | Some (`Abbrev sd) -> add @@ Rocq_elpi_builtins_synterp.LocAbbreviation sd
      | None -> ()
    end;
    begin
      try add @@ Rocq_elpi_builtins_synterp.LocModule (Nametab.locate_module qualid)
      with Not_found -> ()
    end;
    begin
      try add @@ Rocq_elpi_builtins_synterp.LocModuleType (Nametab.locate_modtype qualid)
      with Not_found -> ()
    end;
    !: !l)),
  DocAbove);

  MLCode(Pred("coq.locate",
    In(id, "Name",
    Out(gref,  "GlobalReference",
    Easy {|locates a global definition, inductive type or constructor via its name.
It unfolds syntactic notations, e.g. "Notation old_name := new_name."
It understands qualified names, e.g. "Nat.t".
It understands Rocqlib Registered names using the "lib:" prefix,
eg "lib:core.bool.true".
It's a fatal error if Name cannot be located.|})),
  (fun s _ ~depth:_ -> !: (locate_gref s))),
  DocAbove);
]

[%%if coq = "9.0" || coq= "9.1"]
let locality_of_options (o : options) = o.local <> Some false
[%%else]
let locality_of_options (o : options) = match o.local with
  | Some true -> Libobject.Local
  | Some false -> Libobject.SuperGlobal
  | None -> Libobject.Export
[%%endif]

[%%if coq = "9.0" || coq = "9.1"]
let find_structure_from_projection env ind = Structures.Structure.find_from_projection ind
let find_structure_projections env ind = Structures.Structure.find_projections ind
[%%else]
let find_structure_from_projection env ind = Structures.Structure.find_from_projection env ind
let find_structure_projections env ind = Structures.Structure.find_projections env ind
[%%endif]

[%%if coq = "9.0" || coq = "9.1"]
let next_name_away_with_default_using_types _ _ id na names ty =
  Namegen.next_name_away_with_default_using_types id na names ty
[%%else]
let next_name_away_with_default_using_types = Namegen.next_name_away_with_default_using_types
[%%endif]

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2" || coq = "9.3"]
let globalize_mono_ind_univs uctx =
  uctx, UState.Monomorphic_entry uctx, (fun c -> c), (fun sigma -> sigma)
[%%else]
(* The unification levels of a monomorphic inductive become global levels *)
let globalize_mono_ind_univs uctx =
  let uctx, subst = UnivGen.globalize_context_set uctx in
  let entry = UState.Monomorphic_entry (uctx, subst) in
  uctx, entry, Vars.subst_univs_level_constr (Sorts.QVar.Map.empty, subst),
  demote_entry (entry, ())
[%%endif]

[%%if coq = "9.0" ]
let univ_binder_compat_820 a b = a
[%%else]
let univ_binder_compat_820 a b = b
[%%endif]

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2" || coq = "9.3"]
let ustate_univs_of_ind_entry uctx = UState.Polymorphic_entry uctx
[%%else]
let ustate_univs_of_ind_entry uctx = UState.Polymorphic_entry (UVars.AbstractContext.repr uctx)
[%%endif]

[%%if coq = "9.0" || coq = "9.1"]
let mis_is_recursive { Declarations.mind_recargs } =
  Rtree.is_infinite Declareops.eq_recarg mind_recargs
[%%else]
let mis_is_recursive = Inductiveops.mis_is_recursive
[%%endif]

let coq_elpi_add_predicate functional dbname indexing predname spec ~depth:_ ctx _ state =
  let dbname = Rocq_elpi_utils.string_split_on_char '.' dbname in
  let f = get_accumulate_text_to_db_interp () in
  let local = ctx.options.local = Some true in
  let super_global = ctx.options.local = Some false in
  if local && super_global then CErrors.user_err Pp.(str "coq.elpi.add-predicate: @global! incompatible with @local!");
  let indexing =
    match indexing with
    | B.Given str -> ":index ("^str^") "
    | B.Unspec -> "" in
  let inputs_precede_outputs =
    let rec aux seen_output = function
      | [] -> true
      | (`Output,_) :: rest -> aux true rest
      | (`Input,_) :: rest -> not seen_output && aux seen_output rest
    in aux false spec in
  let spec_text =
    if inputs_precede_outputs then
      (* every input comes before every output: use the modern
         `pred Name In1, In2 -> Out1, Out2.` notation *)
      let inputs, outputs = List.partition (fun (mode,_) -> mode = `Input) spec in
      let pp l = String.concat ", " (List.map (fun (_,ty) -> "("^ty^")") l) in
      match inputs, outputs with
      | [], [] -> ""
      | _, [] -> pp inputs
      | [], _ -> "-> " ^ pp outputs
      | _, _ -> pp inputs ^ " -> " ^ pp outputs
    else
      (* an input follows an output: -> cannot express interleaved modes,
         fall back to the legacy `pred Name i:In1, o:Out1, i:In2.` notation *)
      String.concat ", " (spec |> List.map (fun (mode,ty) ->
        let mode =
          match mode with
          | `Input -> "i:"
          | `Output -> "o:" in
        mode ^ "(" ^ ty ^ ")")) in
  let keyword, functional_attr =
    if not functional then "pred", ""
    else if inputs_precede_outputs then "func", ""
    (* func requires all inputs before all outputs; fall back to the
       attribute form, the only way to mark an interleaved pred functional *)
    else "pred", ":functional " in
  let text = functional_attr ^ indexing ^ keyword ^ " " ^ predname ^ " " ^ spec_text ^ "." in
  let scope = if local then Local else if super_global then SuperGlobal else Regular in
  let loc = to_coq_loc @@ State.get Rocq_elpi_builtins_synterp.invocation_site_loc state in
  f ~loc dbname text scope;
  state, (), []

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2" || coq = "9.3"]
let empty_notation_interp_env = Notation_term.{
  ninterp_var_type = Id.Map.empty;
  ninterp_rec_vars = Id.Map.empty
}
[%%else]
let empty_notation_interp_env = Notation_term.{
  ninterp_var_type = Id.Map.empty;
  ninterp_raw_types = [];
}
[%%endif]

[%%if coq = "9.0" || coq = "9.1" || coq = "9.2" || coq = "9.3"]
let ntn_type_var_constr =
  ((Notation_ops.constr_some_level,empty_subscopes),Id.Set.empty,Notation_term.NtnTypeConstr)
[%%else]
let ntn_type_var_constr =
  Notation_term.((NtnTypeVar (((Notation_ops.constr_some_level,empty_subscopes),Id.Set.empty),NtnTypeVarConstr NtnConstrForConstrAndPatternForPattern)))
[%%endif]

(* Goal (evar) names, as in ?[foo]. Rocq has hierarchical names, as in
   ?p.foo, but they are not supported here *)
[%%if coq = "9.0" || coq = "9.1"]
let evar_key id sigma = Evd.evar_key id sigma
let add_evar_name ev id sigma = Evd.rename ev id sigma
[%%else]
let evar_key id sigma = Evd.evar_key (Libnames.qualid_of_ident id) sigma
let add_evar_name ev id sigma = Evd.add_name ev id sigma
[%%endif]

let evar_of_name sigma name =
  try Some (evar_key (Id.of_string name) sigma)
  with Not_found -> None

(* fails if name is used by another evar *)
let name_evar ~depth state ev name =
  let sigma = get_sigma state in
  match evar_of_name sigma name with
  | Some ev' when Evar.equal ev ev' -> state, (), []
  | Some _ -> raise API.BuiltInPredicate.No_clause
  | None ->
      let sigma = add_evar_name ev (Id.of_string name) sigma in
      let state, gls = set_current_sigma ~depth state sigma in
      state, (), gls

let undefined_evar_of_name sigma name =
  match evar_of_name sigma name with
  | Some ev when Evd.is_undefined sigma ev -> ev
  | _ -> raise API.BuiltInPredicate.No_clause

let coq_rest_builtins =
  let open API.BuiltIn in
  let open Pred in
  let open Notation in
  let open CConv in
  let pp ~depth = P.term depth in
  [
  LPDoc "-- Environment: read ------------------------------------------------";
  LPDoc "Note: The type [term] is defined in coq-HOAS.elpi";

  MLCode(Pred("coq.env.typeof",
    In(gref, "GR",
    COut(closed_ground_term, "Ty",
    Full(global, {|reads the type Ty of a global reference.
Supported attributes:
- @uinstance! I (default: fresh instance I)|}))),
  (fun gr _ ~depth { options } _ state ->
    let type_of_global' state term inst_opt =
      let state, (ty, inst) = type_of_global state term inst_opt in
      state, ty, Some inst
    in
    let state, ty, _, gls =
        compute_with_uinstance ~depth options state type_of_global' gr None in
    state, !: ty, gls)),
  DocAbove);

  MLCode(Pred("coq.env.global",
    InOut(B.ioarg (B.poly "gref"), "GR",
    InOut(B.ioarg (B.poly "term"), "T",
    Full(global, {|turns a global reference GR into a term, or viceversa.
T = (global GR) or, if GR points to a universe polymorphic term,
T = (pglobal GR I).
Supported attributes:
- @uinstance! I (default: fresh instance I)|}))),
  (fun gr t ~depth ({ options } as ctx) csts state ->
    let state, gr_in, _ =
      match gr with
      | NoData -> state, None, []
      | Data maybe_gr ->
          match E.look ~depth maybe_gr with
          | E.App(_,x,[]) ->
              begin match E.look ~depth x with
              | E.CData _ ->
                  let state, gr, gls = gref.Conv.readback ~depth state maybe_gr in
                  state, Some gr, gls
              | _ -> state, None, []
              end
          | _ -> state, None, []
    in
    let state, gr_out, ui_in =
      match t with
      | NoData -> state, None, None
      | Data maybe_t ->
          match is_global_or_pglobal ~depth maybe_t with
          | NotGlobal -> raise No_clause
          | Var -> state, None, None
          | (Global maybe_gr) -> state, maybe_gr, None
          | (PGlobal(maybe_gr,maybe_ui)) -> state, maybe_gr, maybe_ui
      in
    match gr_in, gr_out with
    | Some gr, _ ->
        let state, t, _, gls1 =
          compute_with_uinstance ~depth options state mk_global gr ui_in in
        let state, t, gls2 =
          closed_ground_term.CConv.embed ~depth ctx csts state t in
        state, ?: None +! t, gls1 @ gls2
    | None, Some maybe_gr ->
        let state, gr, gls = gref.Conv.readback ~depth state maybe_gr in
        let state, t, _, gls1 =
          compute_with_uinstance ~depth options state mk_global gr ui_in in
        let state, t, gls2 =
          closed_ground_term.CConv.embed ~depth ctx csts state t in
        state, !: maybe_gr +! t, gls @ gls1 @ gls2
    | None, None -> err Pp.(str "coq.env.global: no input, all arguments are variables"))),
  DocAbove);

  MLCode(Pred("coq.env.indt",
    In(inductive, "reference to the inductive type",
    Out(bool, "tt if the type is inductive (ff for co-inductive)",
    Out(int,  "number of parameters",
    Out(int,  "number of parameters that are uniform (<= parameters)",
    COut(closed_ground_term, "type of the inductive type constructor including parameters",
    Out(list constructor, "list of constructor names",
    COut(!>> B.list closed_ground_term, "list of the types of the constructors (type of KNames) including parameters",
    Full(global, {|reads the inductive type declaration for the environment.
% Supported attributes:
% - @uinstance! I (default: fresh instance I)|})))))))),
  (fun i _ _ _ arity knames ktypes ~depth { env ; options } _ state ->
    let open Declarations in
    let mind, indbo as ind = lookup_inductive env i in
    let co  = mind.mind_finite <> Declarations.CoFinite in
    let lno = mind.mind_nparams in
    let luno = mind.mind_nparams_rec in
    let uinst, state, extra_goals = handle_uinst_option_for_inductive ~depth options i state in
    let arity = if_keep arity (fun () ->
      Inductive.type_of_inductive (ind,uinst)
      |> EConstr.of_constr) in
    let knames = if_keep knames (fun () ->
      CList.(init (Array.length Declarations.(indbo.mind_consnames)) (fun k -> i,k+1))) in
    let ktypes = if_keep ktypes (fun () ->
      Inductive.type_of_constructors (i,uinst) ind
      |> CArray.map_to_list EConstr.of_constr) in
    state, !: co +! lno +! luno +? arity +? knames +? ktypes, extra_goals)),

  DocNext);

  MLCode(Pred("coq.env.indt-block",
    In(inductive, "Ind",
    Out(bool, "tt if the type is inductive (ff for co-inductive)",
    Out(int,  "number of parameters",
    Out(int,  "number of parameters that are uniform (<= parameters)",
    Out(list inductive, "all inductives in the block",
    COut(B.listC closed_ground_term, "types of the inductive types constructors including parameters",
    Out(list (list constructor), "lists of constructor names",
    COut(B.listC (B.listC closed_ground_term), "lists of the types of the constructors (type of KNames) including parameters",
    Full(global, {|reads the inductive type declaration for the environment.|}))))))))),
  (fun i _ _ _ _ arity knames ktypes ~depth { env ; options } _ state ->
    let open Declarations in
    let mind, _indbo as _ind = lookup_inductive env i in
    let co  = mind.mind_finite <> Declarations.CoFinite in
    let lno = mind.mind_nparams in
    let luno = mind.mind_nparams_rec in
    let uinst, state, extra_goals = handle_uinst_option_for_inductive ~depth options i state in
    let arity = if_keep arity (fun () ->
      mind.mind_packets |> CArray.map_to_list (fun ind -> Inductive.type_of_inductive ((mind,ind),uinst) |> EConstr.of_constr)) in
    let knames = if_keep knames (fun () ->
      mind.mind_packets |> Array.to_list |> List.mapi (fun n ind ->
        CList.(init (Array.length Declarations.(ind.mind_consnames)) (fun k -> (fst i, n),k+1)))) in
    let ktypes = if_keep ktypes (fun () ->
      mind.mind_packets |> CArray.map_to_list (fun ind -> 
      Inductive.type_of_constructors (i,uinst) (mind,ind)
      |> CArray.map_to_list EConstr.of_constr)) in
     let inames = CList.(init (Array.length Declarations.(mind.mind_packets)) (fun k -> fst i, k)) in
     state, !:  co +! lno +! luno +! inames +? arity +? knames +? ktypes, extra_goals)),
  DocNext);

  MLCode(Pred("coq.env.indt-decl",
    In(inductive, "reference to the inductive type",
    COut(indt_decl_out,"HOAS description of the inductive type",
    Full(global,{|reads the inductive type declaration for the environment.
% Supported attributes:
% - @uinstance! I (default: fresh instance I)|}))),
  (fun i _ ~depth { env; options } _ state  ->
     let mind, _indbo = lookup_inductive env i in
     let uinst, state, extra_goals = handle_uinst_option_for_inductive ~depth options i state in
     let hd x = match x with [] -> [] | (_,x) :: _ -> List.map implicit_kind_of_status x in
     let packets = Array.to_list mind.Declarations.mind_packets in
     let i_impls = List.mapi (fun indno _ ->
       Impargs.extract_impargs_data (Impargs.implicits_of_global (GlobRef.IndRef (fst i, indno))) |> hd) packets in
     let k_impls = List.mapi (fun indno indbo ->
       let ind = (fst i, indno) in
       let knames = CList.(init (Array.length Declarations.(indbo.mind_consnames)) (fun k -> GlobRef.ConstructRef(ind,k+1))) in
       List.map (fun x -> Impargs.extract_impargs_data (Impargs.implicits_of_global x) |> hd) knames) packets in
     state, !: (fst i, uinst, mind, (i_impls,k_impls)), extra_goals)),
  DocNext);

  MLCode(Pred("coq.env.indc->indt",
    In(constructor,"K",
    Out(inductive,"I",
    Out(int,"N",
    Easy {|finds the inductive I to which constructor K belongs and its position N among the other constructors|}))),
    (fun (i,n) _ _ ~depth -> !: i +! n)),
  DocAbove);

  MLCode(Pred("coq.env.indc",
    In(constructor, "GR",
    Out(int, "ParamNo",
    Out(int, "UnifParamNo",
    Out(int, "Kno",
    COut(closed_ground_term,"Ty",
    Full (global, {|reads the type Ty of an inductive constructor GR, as well as
the number of parameters ParamNo and uniform parameters
UnifParamNo and the number of the constructor Kno (0 based).
Supported attributes:
- @uinstance! I (default: fresh instance I)|})))))),
  (fun (i,k as kon) _ _ _ ty ~depth { env; options } _ state ->
    let open Declarations in
    let mind, indbo as ind = Inductive.lookup_mind_specif env i in
    let lno = mind.mind_nparams in
    let luno = mind.mind_nparams_rec in
    let uinst, state, extra_goals =
      match options.uinstance with
      | NoInstance ->
        if keep ty then
          let state, term =
            fresh_global_instance_in_state ~rigid:UState.univ_flexible_alg state (GlobRef.ConstructRef kon) in
          snd @@ Constr.destConstruct term, state, []
        else
          UVars.Instance.empty, state, []
      | ConcreteInstance i -> i, state, []
      | VarInstance (v_head, v_args, v_depth) ->
        let v' = U.move ~from:v_depth ~to_:depth (E.mkUnifVar v_head ~args:v_args state) in
        let state, term =
          fresh_global_instance_in_state ~rigid:UState.univ_flexible_alg state (GlobRef.ConstructRef kon) in
        let uinst = snd @@ Constr.destConstruct term in
        let state, lp_uinst, extra_goals = uinstance.Conv.embed ~depth state uinst in
        uinst, state,
        API.Conversion.Unify (v', lp_uinst) :: extra_goals
    in
    let ty = if_keep ty (fun () ->
      Inductive.type_of_constructor (kon, uinst) ind
      |> EConstr.of_constr) in
    state, !: lno +! luno +! (k-1) +? ty, extra_goals)),
  DocAbove);

  MLCode(Pred("coq.env.informative?",
    In(inductive, "Ind",
    Read(global, {|Checks if Ind is informative, that is, if
it can be eliminated to build a Type. Inductive types in Type are
informative, as well a singleton types in Prop (which are
regarded as not non-informative).|})),
  (fun i ~depth {env} _ state ->
      let _, indbo = Inductive.lookup_mind_specif env i in
      if Option.has_some indbo.Declarations.mind_squashed then raise No_clause
    )),
  DocAbove);

  MLCode(Pred("coq.env.record?",
    In(inductive, "Ind",
    Out(bool,"PrimProjs",
    Read(global, "checks if Ind is a record (PrimProjs = tt if Ind has primitive projections)"))),
  (fun i _ ~depth {env} _ state ->
      let specif = Inductive.lookup_mind_specif env i in
      match Rocq_elpi_HOAS.mind_record specif with
      | Declarations.PrimRecord _ -> !: true
      | Declarations.FakeRecord -> !: false
      | _ -> raise No_clause
    )),
  DocAbove);

  MLCode(Pred("coq.env.recursive?",
    In(inductive, "Ind",
    Read(global, "checks if Ind is recursive")),
  (fun i ~depth {env} _ state ->
      let _, indbo = Inductive.lookup_mind_specif env i in
      if mis_is_recursive indbo then ()
      else raise No_clause
    )),
  DocAbove);

  MLCode(Pred("coq.env.opaque?",
    In(constant, "GR",
    Read(global, "checks if GR is an opaque constant")),
  (fun c ~depth {env} _ state ->
    match c with
    | Constant c ->
        let open Declareops in
        let cb = Environ.lookup_constant c env in
        if is_opaque cb || not(constant_has_body cb) then ()
        else raise Pred.No_clause
    | Variable v ->
        match Environ.lookup_named v env with
        | Context.Named.Declaration.LocalDef _ -> raise Pred.No_clause
        | Context.Named.Declaration.LocalAssum _ -> ())),
  DocAbove);

  MLCode(Pred("coq.env.univpoly?",
  In(gref, "GR",
  Out(B.int, "PolyArity",
  Read(global, "checks if GR is universe polymorphic and if so returns the number of universe variables"))),
    (fun gr _ ~depth {env} _ _ ->
      if Environ.is_polymorphic env gr then
        let open Declareops in let open Environ in
        let size auctx =
          let qsize, usize = UVars.AbstractContext.size auctx in
          let () = if qsize <> 0 then nYI "sort poly" in
          usize
        in
        match gr with
        | GlobRef.ConstRef c -> !: (size (constant_polymorphic_context (lookup_constant c env)))
        | GlobRef.ConstructRef ((i,_),_)
        | GlobRef.IndRef (i,_) -> !: (size (inductive_polymorphic_context (lookup_mind i env)))
        | GlobRef.VarRef _ -> assert false
      else raise No_clause)),
  DocAbove);

  MLCode(Pred("coq.env.const",
    In(constant,  "GR",
    COut(!>> option closed_ground_term, "Bo",
    COut(closed_ground_term, "Ty",
    Full (global, {|reads the type Ty and the body Bo of constant GR.
Opaque constants have Bo = none.
Supported attributes:
- @uinstance! I (default: fresh instance I)|})))),
  (fun c bo ty ~depth { env ; options } _ state ->
    let type_of_global' state term inst_opt =
      let state, (ty, inst) = type_of_global state term inst_opt in
      state, ty, Some inst
    in
    match c with
    | Constant c ->
      let state, ty_opt, uinst_opt, gl_opt1 =
        if keep ty then
          let state, ty, uinst_opt, gls =
            compute_with_uinstance ~depth options state type_of_global' (GlobRef.ConstRef c) None in
          state, Some ty, uinst_opt, gls
        else
          let uinst_opt =
            match options.uinstance with
            | ConcreteInstance i -> Some i
            | _ -> None
          in
          state, None, uinst_opt, []
      in
      let state, bo_opt, gl_opt2 =
        if keep bo then
          if Declareops.is_opaque (Environ.lookup_constant c env) then
            state, Some None, []
          else
            let state, bo, _, gls2 =
              compute_with_uinstance ~depth options state body_of_constant c uinst_opt in
            state, Some bo, gls2
        else
          state, None, []
      in
      state, ?: bo_opt +? ty_opt, gl_opt1 @ gl_opt2
    | Variable v ->
      let state, ty, gls =
        if keep ty then
          let state, ty, _, gls =
            compute_with_uinstance ~depth options state type_of_global' (GlobRef.VarRef v) None in
          state, Some ty, gls
        else
          state, None, []
      in
      let bo = if_keep bo (fun () ->
        match Environ.lookup_named v env with
        | Context.Named.Declaration.LocalDef(_,bo,_) -> Some (bo |> EConstr.of_constr)
        | Context.Named.Declaration.LocalAssum _ -> None) in
      state, ?: bo +? ty, gls)),
  DocAbove);

  MLCode(Pred("coq.env.const-body",
    In(constant,  "GR",
    COut(!>> option closed_ground_term, "Bo",
    Full (global, {|reads the body of a constant, even if it is opaque.
If such body is none, then the constant is a true axiom.
Supported attributes:
- @uinstance! I (default: fresh instance I)|}))),
  (fun c _ ~depth { env ; options } _ state ->
    match c with
    | Constant c ->
      let state, bo, gls =
        let state, bo, _, gls =
          compute_with_uinstance ~depth options state body_of_constant c None in
        state, bo, gls
      in
      state, !: bo, gls
    | Variable v ->
         state, !: begin
         match Environ.lookup_named v env with
         | Context.Named.Declaration.LocalDef(_,bo,_) -> Some (bo |> EConstr.of_constr)
         | Context.Named.Declaration.LocalAssum _ -> None
         end, [])),
  DocAbove);

  MLCode(Pred("coq.env.primitive?",
    In(constant,  "GR",
    Read (global,"tests if GR is a primitive constant (like uin63 addition) or a primitive type (like uint63)")),
  (fun c ~depth {env} _ state ->
    match c with
    | Constant c ->
        if Environ.is_primitive env c || Environ.is_primitive_type env c then ()
        else raise No_clause
    | Variable v -> raise No_clause)),
  DocAbove);

  Rocq_elpi_builtins_synterp.locate_module;
  Rocq_elpi_builtins_synterp.locate_module_type;

  MLData module_item;

  MLCode(Pred("coq.env.module",
    In(modpath, "MP",
    Out(list module_item, "Contents",
    Read(global, "lists the contents of a module (recurses on submodules) *E*"))),
  (fun mp _ ~depth {env} _ state ->
    let t = in_elpi_module ~depth state mp (Environ.lookup_module mp env) in
    !: t)),
  DocAbove);

  MLCode(Pred("coq.env.module-type",
    In(modtypath, "MTP",
    Out(list id,  "Entries",
    Read (global, "lists the items made visible by module type "^
          "(does not recurse on submodules) *E*"))),
  (fun mp _ ~depth {env} _ state ->
    !: (in_elpi_module_type (Environ.lookup_modtype mp env)))),
  DocAbove);

  MLCode(Pred("coq.env.section-variables",
    Out(list constant, "ConstantsRepresentingVariables",
    Read(unit_ctx, "lists all the section variables, i.e. the global objects that are marked as to be abstracted at the end of the enclosing sections")),
  (fun _ ~depth _ _ state ->
     let { section } = empty_conv_context ~options:(default_options ()) state in
     !: (section |> List.map (fun x -> Variable x)) )),
  DocAbove);

  MLCode(Pred("coq.env.section-contents",
    Out(list (list gref), "GlobalObjects",
    Read(unit_ctx, "lists the global objects that are defined withing the open sections. Inner section first.")),
  (fun _ ~depth _ _ state ->
     let l =
      let safe_env = Global.safe_env () in
      let section = Safe_typing.sections_of_safe_env safe_env in
      let rec aux section =
        match section with
        | None -> []
        | Some s ->
            let section,l = section_close_section s in
            List.concat_map (function
              | Section.SecDefinition c -> [GlobRef.ConstRef c]
              | Section.SecInductive m ->
                  let { Declarations.mind_packets } = Environ.lookup_mind m (Safe_typing.env_of_safe_env safe_env) in
                  List.init (Array.length mind_packets) (fun i -> GlobRef.IndRef(m,i))
              ) l :: aux section
      in
        aux section
    in
     !: l)),
  DocAbove);

  LPCode {|% Deprecated, use coq.env.section-variables
  func coq.env.section -> list constant.
  coq.env.section L :-
    coq.warning "elpi.deprecated" "elpi.env.section" "use coq.env.section-variables in place of coq.env.section",
    coq.env.section-variables L.
  |};

  MLCode(Pred("coq.env.dependencies",
    In(gref, "GR",
    In(B.unspec modpath, "MP",
    Out(gref_set, "Deps",
    Read(unit_ctx, "Computes the direct dependencies of GR. If MP is given, Deps only contains grefs from that module")))),
  (fun root inside _ ~depth _ _ state ->
    let inside = unspec2opt inside in
     !: (dep1 ?inside (get_sigma state) root))),
  DocAbove);

  MLCode(Pred("coq.env.transitive-dependencies",
    In(gref, "GR",
    In(B.unspec modpath, "MP",
    Out(gref_set, "Deps",
    Read(unit_ctx, "Computes the transitive dependencies of GR. If MP is given, Deps only contains grefs from that module")))),
  (fun root inside _ ~depth _ _ state ->
     let inside = unspec2opt inside in
     let sigma = get_sigma state in
     let rec aux seen = function
       | [] -> seen
       | s :: xs when GRSet.is_empty s -> aux seen xs
       | s :: rest ->
          let x = GRSet.min_elt s in
          let s = GRSet.remove x s in
          if GRSet.mem x seen then aux seen (s :: rest)
          else
            let deps = dep1 ?inside sigma x in
            let seen = GRSet.add x seen in
            aux seen (deps :: s :: rest)
     in
     !: (GRSet.remove root @@ aux GRSet.empty [dep1 ?inside sigma root]))),
  DocAbove);

  MLCode(Pred("coq.env.term-dependencies",
    CIn(failsafe_term,"T",
    Out(gref_set, "S",
    Full(proof_context, {|Computes all the grefs S occurring in the term T|}))),
  (fun t _ ~depth proof_context constraints state ->
     let sigma = get_sigma state in
     let s = grefs_of_term sigma t GRSet.add GRSet.empty in
     state, !: s, [])),
  DocAbove);

  MLCode(Pred("coq.env.current-path",
    Out(list B.string, "Path",
    Read(unit_ctx, "lists the current module path")),
  (fun _ ~depth _ _ state -> !: (mp2path (Global.current_modpath ())))),
  DocAbove);

  Rocq_elpi_builtins_synterp.current_section_path;

  LPCode {|% Deprecated, use coq.env.opaque?
  func coq.env.const-opaque? constant.
  coq.env.const-opaque? C :-
    coq.warning "elpi.deprecated" "elpi.const-opaque" "use coq.env.opaque? in place of coq.env.const-opaque?",
    coq.env.opaque? C.
  |};

  LPCode {|% Deprecated, use coq.env.primitive?
  func coq.env.const-primitive? constant.
  coq.env.const-primitive? C :-
    coq.warning "elpi.deprecated" "elpi.const-primitive" "use coq.env.primitive? in place of coq.env.const-primitive?",
    coq.env.primitive? C.
  |};

  LPDoc "-- Environment: write -----------------------------------------------";

  LPDoc ("Note: (monomorphic) universe constraints are taken from ELPI's constraints "^
         "store. Use coq.univ-* in order to add constraints (or any higher "^
         "level facility as coq.typecheck). Load in the context attributes such as "^
         "@univpoly!, @univpoly-cumul!, @udecl! or @udecl-cumul! in order to declare "^
         "universe polymorphic constants or inductives."
         );

  MLCode(Pred("coq.env.add-const",
    In(id,   "Name",
    CIn(B.unspecC closed_ground_term, "Bo",
    CIn(B.unspecC closed_ground_term, "Ty",
    In(flag "opaque?", "Opaque",
    Out(constant, "C",
    Full (global, {|Declare a new constant: C gets a constant derived from Name
and the current module; Ty can be left unspecified and in that case the
inferred one is taken (as in writing Definition x := t); Bo can be left
unspecified and in that case an axiom is added (or a section variable,
if a section is open and @local! is used). Omitting the body and the type is
an error. Note: using this API for declaring an axiom or a section variable is
deprecated, use coq.env.add-axiom or coq.env.add-section-variable instead.
Supported attributes:
- @local! (default: false)
- @using! (default: section variables actually used)
- @univpoly! (default unset)
- @udecl! (default unset)
- @dropunivs! (default: false, drops all universe constraints from the store after the definition)
|})))))),
  (fun id body types opaque _ ~depth {options} _ -> grab_global_env__drop_sigma_univs_if_option_is_set options "coq.env.add-const" (fun state ->
    let local_bkind = if options.local = Some true then Some Glob_term.Explicit else None in
    let state = minimize_universes state in
    (* Maybe: UState.nf_universes on body and type *)
     match body with
     | B.Unspec -> (* axiom *)
       begin match types with
       | B.Unspec ->
         err Pp.(str "coq.env.add-const: both Type and Body are unspecified")
       | B.Given ty ->
       warn_deprecated_add_axiom ();
       let gr, uctx, demote = add_axiom_or_variable "coq.env.add-const" id ty local_bkind options state in
       let state = update_sigma state demote in
       uctx, state, !: (global_constant_of_globref gr), []
     end
    | B.Given body ->
       let sigma = get_sigma state in
       if not (is_ground sigma body) then
         err Pp.(str"coq.env.add-const: the body must be ground. Did you forge to call coq.typecheck-indt-decl?");
       let opaque = opaque = B.Given true in
       let types =
         match types, opaque with
         | B.Unspec, false -> None
         | B.Unspec, true -> (* Coq does not accept opaque definitions with no body *)
            begin try Some (Retyping.get_type_of (get_global_env state) sigma body)
            with
            | Retyping.RetypeError _ -> err Pp.(str"coq.env.add-const: illtyped opaque")
            | e when Rocq_elpi_utils.is_sync_anomaly e -> err Pp.(str"coq.env.add-const: illtyped opaque") end
         | B.Given ty, _ ->
            if not (is_ground sigma ty) then
              err Pp.(str"coq.env.add-const: the type must be ground. Did you forge to call coq.typecheck-indt-decl?");
             Some ty in
       let state, poly, cumul, udecl, _ = poly_cumul_udecl_variance_of_options state options in
       if cumul then err Pp.(str"coq.env.add-const: unsupported attribute @udecl-cumul! or @univpoly-cumul!");
       let kind = Decls.(IsDefinition Definition) in
       let scope = if Option.has_some local_bkind
        then Locality.Discharge
        else Locality.(Global ImportDefaultBehavior) in
       let cinfo = cinfo_make state types options.using ~name:(Id.of_string id) ~typ:types ~impargs:[] () in

       let info = Declare.Info.make ~scope ~kind ~poly:(make_polyflags poly cumul) ~udecl () in

       let used =
         Univ.Level.Set.union
           (universes_of_term state body)
           (Option.default (EConstr.mkRel 1) types |> universes_of_term state) in
       let used = Univ.Level.Set.union used (universes_of_udecl state udecl) in
       let sigma = restricted_sigma_of used state in

       let gr, uctx, demote = declare_definition options.using ~cinfo ~info ~opaque ~body sigma in
       let state = update_sigma state demote in
       let () =
        let lid = CAst.make ~loc:(to_coq_loc @@ State.get Rocq_elpi_builtins_synterp.invocation_site_loc state) (Id.of_string id) in
        match scope with
        | Locality.Discharge -> Dumpglob.dump_definition lid true "var"
        | Locality.Global _ -> Dumpglob.dump_definition lid false "def"
       in
       uctx, state, !: (global_constant_of_globref gr), []))),
  DocAbove);

  MLCode(Pred("coq.env.add-axiom",
    In(id,   "Name",
    CIn(closed_ground_term, "Ty",
    Out(constant, "C",
    Full (global, {|Declare a new axiom: C gets a constant derived from Name
and the current module.
Supported attributes:
- @local! (default: false)
- @univpoly! (default unset)
- @using! (default: section variables actually used)
- @inline! (default: no inlining)
- @inline-at! N (default: no inlining)|})))),
  (fun id ty _ ~depth {options} _ -> grab_global_env "coq.env.add-axiom" (fun state ->
     let gr, uctx, demote = add_axiom_or_variable "coq.env.add-axiom" id ty None options state in
     let state = update_sigma state demote in
     uctx, state, !: (global_constant_of_globref gr), []))),
  DocAbove);

  MLCode(Pred("coq.env.add-section-variable",
    In(id,   "Name",
    In(B.unspec implicit_kind, "I",
    CIn(closed_ground_term, "Ty",
    Out(constant, "C",
    Full (global, {|Declare a new section variable: C gets a constant derived from Name
and the current module.
|}))))),
  (fun id bkind ty _ ~depth {options} _ -> grab_global_env_drop_sigma_keep_univs "coq.env.add-section-variable" (fun state ->
     let bkind = Option.default Glob_term.Explicit (unspec2opt bkind) in
     let gr, uctx, demote = add_axiom_or_variable "coq.env.add-section-variable" id ty (Some bkind) options state in
     let state = update_sigma state demote in
     uctx, state, !: (global_constant_of_globref gr), []))),
  DocAbove);

  LPCode {|
func coq.env.add-context context-decl.
coq.env.add-context context-end.
coq.env.add-context (context-item Name I Ty none Rest) :-
  coq.env.add-section-variable Name I Ty C,
  coq.env.add-context (Rest {coq.env.global (const C)}).
coq.env.add-context (context-item Name _I Ty (some Bo) Rest) :-
  coq.env.add-const Name Bo Ty ff C,
  coq.env.add-context (Rest {coq.env.global (const C)}).
|};

  MLCode(Pred("coq.env.add-indt",
    CIn(indt_decl_in, "Decl",
    Out(inductive, "I",
    Full(global, {|Declares an inductive type.
Supported attributes:
- @dropunivs! (default: false, drops all universe constraints from the store after the definition)
- @primitive! (default: false, makes records primitive)|}))),
  (fun (default_dep_elim,me, uctx, univ_binders, record_info, ind_impls) _ ~depth {options} _ -> grab_global_env__drop_sigma_univs_if_option_is_set options "coq.env.add-indt" (fun state ->
     let sigma = get_sigma state in
     if not (is_mutual_inductive_entry_ground me sigma) then
       err Pp.(str"coq.env.add-indt: the inductive type declaration must be ground. Did you forget to call coq.typecheck-indt-decl?");
     (* A record without fields cannot be primitive: declare it as a regular
        record instead of letting Rocq warn that it could not be made primitive *)
     let me, primitive_expected = match record_info with
      | Some(p, _ :: _) -> me, p
      | Some(_, []) -> { me with Entries.mind_entry_record = Some None }, false
      | None -> me, false in
     let (uentry, uentry', ubinders, uctx, glob, demote) =
       let open Entries in
       match me.mind_entry_universes with
       | Monomorphic_ind_entry ->
          let uctx, uentry', glob, demote = globalize_mono_ind_univs uctx in
          (Monomorphic_entry, uentry', univ_binders, uctx, glob, demote)
       | Template_ind_entry _ -> nYI "template polymorphic inductives"
       | Polymorphic_ind_entry uctx' ->
          (Polymorphic_entry uctx', ustate_univs_of_ind_entry uctx', univ_binders, uctx,
           (fun c -> c), (fun sigma -> sigma))
       in
     let () = Global.push_context_set uctx in
     let mind =
       let univ_binders = univ_binder_compat_820 (uentry', ubinders) univ_binders in
       declare_mutual_inductive_with_eliminations ~primitive_expected ~default_dep_elim me univ_binders ind_impls in
     let ind = mind, 0 in
     let lid_of id = CAst.make ~loc:(to_coq_loc @@ State.get Rocq_elpi_builtins_synterp.invocation_site_loc state) id in
     begin match record_info with
     | None -> (* regular inductive *)
        List.iter (fun { Entries.mind_entry_typename = id; mind_entry_consnames = cids; _ } ->
          Dumpglob.dump_definition (lid_of id) false "ind";
          List.iter (fun x -> Dumpglob.dump_definition (lid_of x) false "constr") cids)
          me.Entries.mind_entry_inds
     | Some (primitive,field_specs) -> (* record: projection... *)
         let id = match me.Entries.mind_entry_inds with
           | [ { Entries.mind_entry_typename = id; _ } ] -> id
           | _ -> assert false in
         let names, flags =
           List.(split (map lp2record_field_spec field_specs))
         in
         let is_implicit = List.map (fun _ -> []) names in
         let open Entries in
         let k_ty = glob List.(hd (hd me.mind_entry_inds).mind_entry_lc) in
         let fields_as_relctx = Term.prod_decls k_ty in
         let projections =
           declare_projections ind ~kind:Decls.Definition
             (uentry, ubinders)
             (Names.Id.of_string "record")
             flags is_implicit fields_as_relctx
         in
         let struc = Structures.Structure.make (Global.env()) ind projections in
         Record.Internal.declare_structure_entry struc;
         Dumpglob.dump_definition (lid_of id) false "rec";
         List.iter (function
           | Names.Name id -> Dumpglob.dump_definition (lid_of id) false "proj"
           | Names.Anonymous -> ()) names;
      end;
      uctx, update_sigma state demote, !: ind, []))),
  DocAbove);

  LPDoc "Interactive module construction";

  MLData module_inline_default;

  MLCode(Pred("coq.env.fresh-global-id",
    In(id,"ID",
    Out(id,"FID",
    Easy {|Generates an id FID which is fresh in
the current module and looks similar to ID, i.e. it is ID concatenated
with a number, starting from 1.
[coq.env.fresh-global-id X X] can be used to check if X is taken|})),
    (fun id _ ~depth ->
      let l = Names.Label.of_id (Names.Id.of_string_soft id) in
      if not (Safe_typing.exists_objlabel l (Global.safe_env ())) then !: id
      else
        let rec fresh n =
          let id = id ^ string_of_int n in
          let l = Names.Label.of_id (Names.Id.of_string_soft id) in
          if not (Safe_typing.exists_objlabel l (Global.safe_env ())) then !: id
          else fresh (n+1)
        in
          fresh 1
      )),
  DocAbove);

  (* XXX When Coq's API allows it, call vernacentries directly *)
  MLCode(Pred("coq.env.begin-module-functor",
    In(id, "The name of the functor",
    In(B.unspec (option modtypath), "Its module type (optional)",
    In(B.unspec (list (pair id modtypath)), "Parameters of the functor (optional)",
    Full(unit_ctx, "Starts a functor" ^ Rocq_elpi_builtins_synterp.synterp_api_doc)))),
  (fun name mp params ~depth _ _ -> grab_global_env "coq.env.begin-module-functor" (fun state ->
     let state, _ = Rocq_elpi_builtins_synterp.SynterpAction.pop_BeginModule (name,mp,params) state in
     Univ.ContextSet.empty, state, (), []))),
  DocNext);

  LPCode {|
func coq.env.begin-module id, option modtypath -> .
coq.env.begin-module Name MP :- coq.env.begin-module-functor Name MP [].
|};

  (* XXX When Coq's API allows it, call vernacentries directly *)
  MLCode(Pred("coq.env.end-module",
    Out(modpath, "ModPath",
    Full(unit_ctx, "end the current module that becomes known as ModPath *E*" ^ Rocq_elpi_builtins_synterp.synterp_api_doc)),
  (fun _ ~depth _ _ -> grab_global_env_drop_sigma "coq.env.end-module" (fun state ->
    let state, mp = Rocq_elpi_builtins_synterp.SynterpAction.pop_EndModule () state in
    state, ?: mp, []))),
    DocAbove);

  (* XXX When Coq's API allows it, call vernacentries directly *)
  MLCode(Pred("coq.env.begin-module-type-functor",
    In(id, "The name of the functor",
    In(B.unspec (list (pair id modtypath)), "The parameters of the functor (optional)",
    Full(unit_ctx,"Starts a module type functor *E*" ^ Rocq_elpi_builtins_synterp.synterp_api_doc))),
  (fun id params ~depth _ _ -> grab_global_env "coq.env.begin-module-type-functor" (fun state ->
    let state, _ = Rocq_elpi_builtins_synterp.SynterpAction.pop_BeginModuleType (id,params) state in
    Univ.ContextSet.empty, state, (), []))),
  DocNext);

  LPCode {|
func coq.env.begin-module-type id ->.
coq.env.begin-module-type Name :-
  coq.env.begin-module-type-functor Name [].
|};

  (* XXX When Coq's API allows it, call vernacentries directly *)
  MLCode(Pred("coq.env.end-module-type",
    Out(modtypath, "ModTyPath",
    Full(unit_ctx, "end the current module type that becomes known as ModPath *E*" ^ Rocq_elpi_builtins_synterp.synterp_api_doc)),
  (fun _ ~depth _ _ -> grab_global_env_drop_sigma "coq.env.end-module-type" (fun state ->
     let state, mp = Rocq_elpi_builtins_synterp.SynterpAction.pop_EndModuleType () state in
     state, ?: mp, []))),
  DocAbove);

  MLCode(Pred("coq.env.apply-module-functor",
    In(id, "The name of the new module",
    In(B.unspec (option modtypath), "Its module type (optional)",
    In(B.unspec modpath, "The functor being applied (optional)",
    In(B.unspec (list modpath), "Its arguments (optional)",
    In(B.unspec module_inline_default, "Arguments inlining (optional)",
    Out(modpath, "The modpath of the new module",
    Full(unit_ctx, "Applies a functor *E*" ^ Rocq_elpi_builtins_synterp.synterp_api_doc))))))),
  (fun name mp f arguments inline _ ~depth _ _ -> grab_global_env "coq.env.apply-module-functor" (fun state ->
      let state, mp = Rocq_elpi_builtins_synterp.SynterpAction.pop_ApplyModule (name,mp,f,arguments,inline) state in
      Univ.ContextSet.empty, state, ?: mp, []))),
  DocNext);

  MLCode(Pred("coq.env.apply-module-type-functor",
    In(id, "The name of the new module type",
    In(B.unspec modtypath, "The functor (optional)",
    In(B.unspec (list modpath), "Its arguments (optional)",
    In(B.unspec module_inline_default, "Arguments inlining (optional)",
    Out(modtypath, "The modtypath of the new module type",
    Full(unit_ctx, "Applies a type functor *E*" ^ Rocq_elpi_builtins_synterp.synterp_api_doc)))))),
  (fun name f arguments inline _ ~depth _ _ -> grab_global_env "coq.env.apply-module-type-functor" (fun state ->
      let state, mp = Rocq_elpi_builtins_synterp.SynterpAction.pop_ApplyModuleType (name,f,arguments,inline) state in
      Univ.ContextSet.empty, state, ?: mp, []))),
  DocNext);

  (* XXX When Coq's API allows it, call vernacentries directly *)
  MLCode(Pred("coq.env.include-module",
    In(modpath, "ModPath",
    In(B.unspec module_inline_default, "Inline (optional)",
    Full(unit_ctx, "is like the vernacular Include, Inline can be omitted *E*" ^ Rocq_elpi_builtins_synterp.synterp_api_doc))),
  (fun mp i ~depth _ _ -> grab_global_env "coq.env.include-module" (fun state ->
      let state, _ = Rocq_elpi_builtins_synterp.SynterpAction.pop_IncludeModule (mp,i) state in
      Univ.ContextSet.empty, state, (), []))),
  DocAbove);

  (* XXX When Coq's API allows it, call vernacentries directly *)
  MLCode(Pred("coq.env.include-module-type",
    In(modtypath, "ModTyPath",
    In(B.unspec module_inline_default, "Inline (optional)",
    Full(unit_ctx, "is like the vernacular Include Type, Inline can be omitted  *E*" ^ Rocq_elpi_builtins_synterp.synterp_api_doc))),
  (fun mp i ~depth _ _ -> grab_global_env "coq.env.include-module-type" (fun state ->
     let state,_ = Rocq_elpi_builtins_synterp.SynterpAction.pop_IncludeModuleType (mp,i) state in
     Univ.ContextSet.empty, state, (), []))),
  DocAbove);

  MLCode(Pred("coq.env.import-module",
    In(modpath, "ModPath",
    Full(unit_ctx, "is like the vernacular Import *E*")),
  (fun mp ~depth _ _ -> grab_global_env "coq.env.import-module" (fun state ->
     let state, _ = Rocq_elpi_builtins_synterp.SynterpAction.pop_ImportModule mp state in
     Univ.ContextSet.empty, state, (), []))),
  DocAbove);

  MLCode(Pred("coq.env.export-module",
    In(modpath, "ModPath",
    Full(unit_ctx, "is like the vernacular Export *E*")),
  (fun mp ~depth _ _ -> grab_global_env "coq.env.export-module" (fun state ->
     let state, _ = Rocq_elpi_builtins_synterp.SynterpAction.pop_ExportModule mp state in
     Univ.ContextSet.empty, state, (), []))),
  DocAbove);

  LPDoc
{|Support for sections is limited, in particular sections and
Coq quotations may interact in surprising ways. For example
  Section Test.
  Variable x : nat.
  Elpi Query lp:{{ coq.say {{ x }} }}.
works since x is a global Coq term while
  Elpi Query lp:{{
    coq.env.begin-section "Test",
    coq.env.add-const "x" _ {{ nat }} _ @local! GRX,
    coq.say {{ x }}
  }}.
may work in a surprising way or may not work at all since
x is resolved before the section is started hence it cannot
denote the same x as before.|};

  MLCode(Pred("coq.env.begin-section",
    In(id, "Name",
    Full(unit_ctx, "starts a section named Name *E*")),
  (fun id ~depth _ _ -> grab_global_env "coq.env.begin-section" (fun state ->
     let state, _ = Rocq_elpi_builtins_synterp.SynterpAction.pop_BeginSection id state in
     Univ.ContextSet.empty, state, (), []))),
  DocAbove);

  MLCode(Pred("coq.env.end-section",
    Full(unit_ctx, "end the current section *E*"),
  (fun ~depth _ _ -> grab_global_env_drop_sigma "coq.env.end-section" (fun state ->
    let { section } = empty_conv_context ~options:(default_options ()) state in
    let state = State.update clauses_for_later_interp state (List.filter (fun (_, _, vars, _) ->
      not (List.exists (fun v -> List.mem v section) vars)
    )) in
     let state, _ = Rocq_elpi_builtins_synterp.SynterpAction.pop_EndSection () state in
     state, (), []))),
  DocAbove);

  MLCode(Pred("coq.env.projections",
    In(inductive, "StructureName",
    Out(list (option constant), "Projections",
    Read (global, "given a record StructureName lists all projections"))),
  (fun i _ ~depth _ _ state ->
    let env = get_global_env state in
    !: ((try find_structure_projections env i with Not_found -> []) |>
      CList.map (Option.map (fun x -> Constant x))))),
  DocAbove);

  MLCode(Pred("coq.env.projection?",
    In(constant, "Constant",
    Out(B.int, "Number of parameters",
    Read (global, "if the constant is a projection, returns the number of parameters of its record."))),
    (fun c _ ~depth _ _ state ->
      let env = get_global_env state in
      let c = match c with Constant t -> t | _ -> raise No_clause in
      try !: ((find_structure_from_projection env c).nparams)
      with Not_found -> raise No_clause)),
  DocAbove);

  MLCode(Pred("coq.env.primitive-projections",
    In(inductive, "StructureName",
    Out(list (option (pair projection int)), "Projections",
    Read (global, "given a record StructureName lists all primitive projections"))),
  (fun i _ ~depth _ _ state ->
      let env = get_global_env state in
      !: (find_structure_projections env i |>
        CList.map (fun o -> Option.bind o (fun x ->
          Option.bind (Structures.PrimitiveProjections.find_opt x) (fun c ->
            let c = Names.Projection.make c false in
            let np = Names.Projection.npars c in
            let na = Names.Projection.arg c in
            Some (c, np + na))))))),
  DocAbove);

  MLCode(Pred("coq.env.primitive-projection?",
    InOut(B.ioarg projection, "Projection",
    InOut(B.ioarg constant, "Compatibility constant",
    Out(int, "Index",
    Read(global, "Relates a primitive projection to its compatibility constant. Index is set to the constructor argument extracted by the projection (starting from 0).")))),
    (fun p c _ ~depth conv_context _ _ ->
      match p, c with
      | _, Data (Variable c) -> raise No_clause
      | Data p, Data (Constant c) ->
          if Environ.QConstant.equal conv_context.env (get_projection_constant conv_context.env (Projection.repr p)) c then ?: None +? None +! Names.Projection.(arg p + npars p) else raise No_clause
      | NoData, NoData -> elpi_type_error "coq.env.primitive-projection?: got no input data"
      | Data p, NoData -> ?: None +! (Constant (get_projection_constant conv_context.env (Projection.repr p))) +! Names.Projection.(arg p + npars p)
      | NoData, Data (Constant c) ->
          (match Environ.constant_opt_value_in conv_context.env (UVars.in_punivs c) with
          | None -> raise No_clause
          | Some p ->
            let rec get_proj c =
              match Constr.kind c with
              | Lambda (_, _, t) -> get_proj t
              | App (hd, _) -> get_proj hd
              | Proj (p, _, _) -> p
              | _ -> raise No_clause
            in
            let p = get_proj p in
            !: p +? None +! Names.Projection.(arg p + npars p)))),
  DocAbove);

  LPDoc "-- Sorts (and their universe level, if applicable) ----------------";
  LPDoc {|Warning: universe polymorphism has to be considered experimental *E* as
a feature, not just as a set of APIs. Unfortunately some of the
current complexity is exposed to the programmer, bare with us.

The big bang is that in Coq one has terms, types and sorts (which are
the types of types). Some sorts (as of today only Type) some with
a universe level, on paper Type_i for some i. At the sort level
Coq features some form of subtyping: a function expecting a function
to Type, e.g. nat -> Type, can receive a function to Prop, since
Prop <= Type. So far, so good. But what are these levels i exactly?

Universe levels are said to be "algebraic", they are made of
variables (see the next section) and the two operators +1 and max.
This is a sort of internal optimization that leaks to the
user/programmer. Indeed these universe levels cannot be (directly) used
in all APIs morally expecting a universe level "i", in particular
the current constraint engine cannot handle constraint with an
algebraic level on the right, e.g. i <= j+1. Since some APIs only
accept universe variables, we provide the coq.univ.variable API
which is able to craft a universe variable which is roughly
equivalent to an algebraic universe, e.g. k such that j+1 = k.

Rocq-Elpi systematically purges algebraic universes from terms (and
types and sorts) when one reads them from the environment. This
makes the embedding of terms less precise than what it could be.
The different data types stay, since Coq will eventually become
able to handle algebraic universes consistently, making this purging
phase unnecessary.|};
  MLData univ;
  MLDataC sort;

  MLCode(Pred("coq.sort.leq",
    CIn(sort, "S1",
    CIn(sort, "S2",
    Full(global, "constrains S1 <= S2"))),
  (fun u1 u2 ~depth { options } _ -> grab_global_env "coq.sort.leq" (fun state ->
    if Sorts.equal u1 u2 then Univ.ContextSet.empty, state, (),[]
    else
      let state, u2 = if true (* options.algunivs != Some true *)
      then purge_algebraic_univs_sort state (EConstr.ESorts.make u2)
      else state, u2 in
    Univ.ContextSet.empty, add_universe_constraint state (constraint_leq u1 u2), (),[]))),
  DocAbove);

  MLCode(Pred("coq.sort.eq",
    CIn(sort, "S1",
    CIn(sort, "S2",
    Full(global, "constrains S1 = S2"))),
  (fun u1 u2 ~depth { options } _ -> grab_global_env "coq.sort.eq" (fun state ->
    if Sorts.equal u1 u2 then Univ.ContextSet.empty, state, (),[]
    else
      let state, u2 = if true (* options.algunivs != Some true *)
      then purge_algebraic_univs_sort state (EConstr.ESorts.make u2)
      else state, u2 in
      Univ.ContextSet.empty, add_universe_constraint state (constraint_eq u1 u2), (), []))),
  DocAbove);

  MLCode(Pred("coq.sort.sup",
    CIn(sort, "S1",
    CIn(sort, "S2",
    Full(global,  "constrains S2 = S1 + 1"))),
  (fun u1 u2 ~depth _ _ state -> univ_super state u1 u2, (), [])),
  DocAbove);

  MLCode(Pred("coq.sort.pts-triple",
    CIn(sort, "S1",
    CIn(sort, "S2",
    CInOut(B.ioargC_flex sort, "S3",
    Full(global,  "constrains S3 = sort of product with domain in S1 and codomain in S2")))),
  (fun u1 u2 u3 ~depth _ _ state ->
    let state, u3' = univ_product state u1 u2 in
    match u3 with
    | NoData -> state, !: u3', []
    | Data u3 -> add_universe_constraint state (constraint_eq u3 u3'), ?: None, [])),
    DocAbove);

  MLCode(Pred("coq.univ.print",
    Read(unit_ctx,  "prints the set of universe constraints"),
  (fun ~depth _ _ state ->
    let sigma = get_sigma state in
    let uc = Evd.ustate sigma in
    Feedback.msg_notice Pp.(str "Universe constraints: " ++ UState.pr uc);
    ())),
  DocAbove);

  MLCode(Pred("coq.univ.new",
    Out(univ, "U",
    Full(unit_ctx, "A fresh universe.")),
  (fun _ ~depth _ _ state ->
     let state, (_,u) = new_univ_level_variable state in
     state, !: u, [])),
  DocAbove);

  MLCode(Pred("coq.univ.alg-super",
    In(univ,"U",
    Out(univ,"V",
    Full(unit_ctx,  "relates a univ U to its algebraic successor V, that is U+1 and not any V s.t. U < V"))),
  (fun u _ ~depth _ _ state ->
    state, !: (Univ.Universe.super u), [])),
  DocAbove);

  MLCode(Pred("coq.univ.alg-max",
    In(univ, "U1",
    In(univ, "U2",
    Out(univ, "UMax",
    Full(unit_ctx, "relates univs U1 and U2 to their algebraic maximum UMax, that is max(U1, U2)")))),
  (fun u1 u2 _ ~depth _ _ state ->
    state, !: (Univ.Universe.sup u1 u2), [])),
  DocAbove);

  MLCode(Pred("coq.univ",
    InOut(B.ioarg id, "Name",
    InOut(B.ioarg univ, "U",
    Read(unit_ctx, "Finds a named unvierse. Can fail."))),
  (fun nl u ~depth _ _ state ->
     match nl, u with
     | Data nl, _ ->
         begin try ?: None +! (Univ.Universe.make @@ Evd.universe_of_name (get_sigma state) (Id.of_string_soft nl))
         with Not_found -> raise No_clause end
     | _, Data u ->
         begin match Univ.Universe.level u with
         | None -> raise Not_found
         | Some u ->
            let l = Id.Map.bindings @@ snd @@ Evd.universe_binders (get_sigma state) in
            begin try !: (Id.to_string @@ fst @@ List.find (fun (_,u') -> Univ.Level.equal u u') l) +? None
            with Not_found -> raise No_clause end end
     | NoData, NoData -> err Pp.(str "coq.univ: both argument were omitted"))),
  DocAbove);

  MLCode(Pred("coq.univ.global?",
    In(univ, "U",
    Easy "succeeds if U is a global universe"),
  (fun u ~depth ->
    let env = Global.env () in
    match Univ.Universe.level u with
    | Some l when is_global_level env l -> ()
    | _ -> raise No_clause (* err Pp.(Univ.Universe.pr u ++ str " is not global") *)
  )),
  DocAbove);

  MLCode(Pred("coq.univ.constraints",
    Out(B.list universe_constraint, "CL",
    Full(unit_ctx,  "gives the list of constraints, see also coq.univ.variable.constraints")),
   (fun _ ~depth _ _ state ->
      let sigma = get_sigma state in
      let ustate = Evd.ustate sigma in
      let constraints = univs_of_csts ustate in
      state, !: (univ_csts_to_list constraints), []
    )),
  DocAbove);

  LPDoc "-- Universe variables ------";

  MLData universe_level_variable;

  MLCode(Pred("coq.univ.variable",
    InOut(B.ioarg univ,"U",
    InOut(B.ioarg universe_level_variable,"L",
    Full(unit_ctx,  "relates a univ.variable L to a univ U"))),
  (fun u l ~depth _ _ state ->
    match u, l with
    | Data u, NoData ->
        let state, l, _, _ = force_level_of_universe state u in
        state, ?: None +! l, []
    | NoData, Data l ->
        state, !: (Univ.Universe.make l) +? None, []
    | NoData, NoData ->
        let state, (l,u) = new_univ_level_variable state in
        state, !: u +! l, []
    | Data u, Data l ->
      let w = Sorts.sort_of_univ (Univ.Universe.make l) in
      let state = add_universe_constraint state (constraint_leq (Sorts.sort_of_univ u) w) in
      state, ?: None +? None, [])),
  DocAbove);

  MLCode(Pred("coq.univ.variable.constraints",
    In(universe_level_variable, "L",
    Out(B.list universe_constraint, "CL",
    Full(unit_ctx,  "gives the list of constraints on L. Can be used to craft a strict upoly-decl"))),
   (fun v _ ~depth _ _ state ->
      let sigma = get_sigma state in
      let ustate = Evd.ustate sigma in
      let constraints = univs_of_csts ustate in
      let v_constraints = ucsts_filter (fun (l1,_,l2) -> Univ.Level.(equal v l1 || equal v l2)) constraints in
      state, !: (univ_csts_to_list v_constraints), []
    )),
  DocAbove);

  MLCode(Pred("coq.univ.variable.of-term",
    CIn(term,"T",
    Out(universe_level_set,"S",
    Full (proof_context,"collects all univ.variables occurring in T"))),
    (fun t _ ~depth coq_ctx _ state ->
      let s = universes_of_term state t in
      let s = Univ.Level.Set.fold UnivLevelSet.add s UnivLevelSet.empty in
      state, !: s, [])),
  DocAbove);

  LPDoc "-- Universe instance (for universe polymorphic global terms) ------";

  LPDoc {|As of today a universe polymorphic constant can only be instantiated
with universe level variables. That is f@{Prop} is not valid, nor
is f@{u+1}. One can only write f@{u} for any u.

A univ-instance is morally a list of universe level variables,
but its list syntax is hidden in the terms. If you really need to
craft or inspect one of these, the following APIs can help you.

Most of the time the user is expected to use coq.env.global which
crafts a fresh, appropriate, universe instance and possibly unify that
term (of the instance it contains) with another one.|};

  MLData uinstance;

  MLCode(Pred("coq.univ-instance",
    InOut(B.ioarg uinstance, "UI",
    InOut(B.ioarg (list B.(ioarg_poly "univ.variable")), "UL",
    Full(global, "relates a univ-instance UI and a list of universe level variables UL"))),
  (fun uinst_arg univs_arg ~depth { env ; options } _ state ->
    match uinst_arg, univs_arg with
    | Data uinst, _ ->
      let elpi_term_of_level state l =
        let state, t, gls = universe_level_variable.Conv.embed ~depth state l in
        assert (gls = []);
        state, mkData t
      in
      let quals, univs = UVars.Instance.to_array uinst in
      let () = if not (CArray.is_empty quals) then nYI "sort poly" in
      let state, univs =
        CArray.fold_left_map elpi_term_of_level state univs in
      state, ?: None +! Array.to_list univs, []
    | NoData, Data univs ->
      let readback_or_new state = function
        | NoData -> let state, (l,_) = new_univ_level_variable state in state, l, []
        | Data t -> universe_level_variable.Conv.readback ~depth state t in
      let state, levels, gls = U.map_acc readback_or_new state univs in
      state, !: (UVars.Instance.of_array ([||], Array.of_list levels)) +? None, gls
    | NoData, NoData ->
      err (Pp.str "coq.univ-instance called with no input argument")
  )),
  DocAbove);

  MLCode(Pred("coq.univ-instance.unify-eq",
    In(gref, "GR",
    In(uinstance, "UI1",
    In(uinstance, "UI2",
    InOut(B.ioarg B.diagnostic, "Diagnostic",
    Full(global, "unifies the two universe instances for the same gref"))))),
  (fun gr ui1 ui2 diag ~depth { env } _ state ->
    unify_instances_gref gr ui1 ui2 diag env state EConstr.eq_constr_universes)),
  DocAbove);

  MLCode(Pred("coq.univ-instance.unify-leq",
    In(gref, "GR",
    In(uinstance, "UI1",
    In(uinstance, "UI2",
    InOut(B.ioarg B.diagnostic, "Diagnostic",
    Full(global, "unifies the two universe instances for the same gref. Note: if the GR is not *cumulative* (see Cumulative or #[universes(cumulative)]) then this API imposes an equality constraint."))))),
  (fun gr ui1 ui2 diag ~depth { env } _ state ->
    unify_instances_gref gr ui1 ui2 diag env state EConstr.leq_constr_universes)),
  DocAbove);

  LPDoc "-- Declaration of universe polymorphic global terms -----------";

  LPDoc {|These are the data types used to declare how constants
and inductive types should be declared (see also the @udecl! and
@udecl-cumul! macros). Note that only inductive types can be
declared as cumulative.|};

  MLData universe_constraint;
  MLData universe_variance;
  MLData universe_decl;

  LPDoc "-- Primitive --------------------------------------------------------";

  MLData Rocq_elpi_utils.uint63;
  MLData Rocq_elpi_utils.float64;
  MLData Rocq_elpi_utils.pstring;
  MLData Rocq_elpi_utils.projection;
  MLData Rocq_elpi_utils.parray;
  MLData primitive_value;

  MLCode(Pred("coq.uint63->int",
    In(Rocq_elpi_utils.uint63,"U",
    Out(B.int,"I",
    Easy "Transforms a primitive unsigned integer U into an elpi integer I. Fails if it does not fit.")),
    (fun u _ ~depth:_ ->
       if Uint63.le u (Uint63.of_int max_int) then
         let _, l = Uint63.to_int2 u in
         !: l
       else raise No_clause)),
  DocAbove);

  MLCode(Pred("coq.int->uint63",
    In(B.int,"I",
    Out(Rocq_elpi_utils.uint63,"U",
    Easy "Transforms an elpi integer I into a primitive unsigned integer U. Fails if I is negative.")),
    (fun i _ ~depth:_ ->
       if i >= 0 then !: (Uint63.of_int i) else raise No_clause)),
  DocAbove);

  MLCode(Pred("coq.float64->float",
    In(Rocq_elpi_utils.float64,"F64",
    Out(B.float,"F",
    Easy "Transforms a primitive float on 64 bits to an elpi one. Currently, it should not fail.")),
    (fun f _ ~depth:_ ->
       let s = Float64.to_hex_string f in
       try !: (float_of_string s)
       with Failure _ -> raise No_clause)),
  DocAbove);

  MLCode(Pred("coq.float->float64",
    In(B.float,"F",
    Out(Rocq_elpi_utils.float64,"F64",
    Easy "Transforms an elpi float F to a primitive float on 64 bits. Currently, it should not fail.")),
    (fun f _ ~depth:_ ->
       !: (Float64.of_float f))),
  DocAbove);

  MLCode(Pred("coq.primitive.projection-unfolded",
    InOut(B.ioarg projection,"P",
    InOut(B.ioarg projection,"PU",
    Read(global, "Relates a primitive projection P to its unfolded version PU. PU is still a primitive projection, but it is displayed as a match and some Ltac code can see that."))),
    (fun p q ~depth:_ conv_context _ _ ->
      let test_folded = function Data x -> if Projection.unfolded x then raise No_clause | _ -> () in
      let test_unfolded = function Data x -> if not (Projection.unfolded x) then raise No_clause | _ -> () in
      test_folded p;
      test_unfolded q;
      match p, q with
      | Data p, Data q ->
          if Environ.QProjection.Repr.equal conv_context.env (Projection.repr p) (Projection.repr q) then ?: None +? None else raise No_clause
      | NoData, NoData -> elpi_type_error "coq.projection.unfolded: got no input data"
      | Data p, NoData -> ?: None +! Projection.(make (repr p) true)
      | NoData, Data q -> !: Projection.(make (repr q) false) +? None
      )),
    DocAbove);

  MLCode(Pred("coq.pstring->string",
    In(Rocq_elpi_utils.pstring,"PS",
    Out(B.string,"S",
    Easy "Transforms a Coq primitive string to an elpi string. It does not fail.")),
    (fun s _ ~depth:_ -> !: (string_of_pstring s))),
  DocAbove);

  MLCode(Pred("coq.string->pstring",
    In(B.string,"S",
    Out(Rocq_elpi_utils.pstring,"PS",
    Easy "Transforms an elpi string into a Coq primitive string. It fails if the lenght of S is greater than the maximal primitive string length.")),
    (fun s _ ~depth:_ ->
       match pstring_of_string s with
       | Some s -> !: s
       | None -> raise No_clause)),
  DocAbove);

  MLCode(Pred("coq.primitive.array.make",
    In(B.int,"Size",
    CIn(closed_ground_term,"Default",
    Out(Rocq_elpi_utils.parray,"A",
    Read(global, "Creates a primitive array of size Size filled with Default. Raises an error if Default is not a primitive value (uint63/float64/pstring, or an array thereof).")))),
    (fun size default _ ~depth _ _ state ->
       let sigma = get_sigma state in
       if not (is_valid_primitive_value sigma default) then
         elpi_type_error "coq.primitive.array.make: Default is not a ground, closed, primitive value (uint63/float64/pstring, or an array thereof)"
       else
         !: (Array.make (max size 0) default, default, classify_primitive_value sigma default))),
  DocAbove);

  MLCode(Pred("coq.primitive.array.size",
    In(Rocq_elpi_utils.parray,"A",
    Out(B.int,"Size",
    Easy "Size of a primitive array.")),
    (fun (data,_,_) _ ~depth:_ -> !: (Array.length data))),
  DocAbove);

  MLCode(Pred("coq.primitive.array.dflt",
    In(Rocq_elpi_utils.parray,"A",
    COut(closed_ground_term,"Default",
    Read(global, "The default value of a primitive array."))),
    (fun (_,dflt,_) _ ~depth _ _ state -> !: dflt)),
  DocAbove);

  MLCode(Pred("coq.primitive.array.get",
    In(Rocq_elpi_utils.parray,"A",
    In(B.int,"I",
    COut(closed_ground_term,"X",
    Read(global, "Gets the I-th element of A. If I is out of bounds, X is A's default value.")))),
    (fun (data,dflt,_) i _ ~depth _ _ state ->
       !: (if i < 0 || i >= Array.length data then dflt else data.(i)))),
  DocAbove);

  MLCode(Pred("coq.primitive.array.set",
    In(Rocq_elpi_utils.parray,"A",
    In(B.int,"I",
    CIn(closed_ground_term,"X",
    Out(Rocq_elpi_utils.parray,"A1",
    Read(global, "Sets the I-th element of A to X, returning the updated array A1. If I is out of bounds, A1 = A. Raises an error if X is not a primitive value of the same kind as A's elements."))))),
    (fun (data,dflt,ty) i x _ ~depth _ _ state ->
       let env = get_global_env state and sigma = get_sigma state in
       if i < 0 || i >= Array.length data then !: (data,dflt,ty)
       else if not (is_valid_primitive_value sigma x) then
         elpi_type_error "coq.primitive.array.set: X is not a ground, closed, primitive value (uint63/float64/pstring, or an array thereof)"
       else if classify_primitive_value sigma x <> ty
       then elpi_type_error (Printf.sprintf "coq.primitive.array.set: %s is not a primitive value of the expected kind %s"
              (Pp.string_of_ppcmds (Printer.pr_econstr_env env sigma x))
              (Pp.string_of_ppcmds (Printer.pr_econstr_env env sigma (econstr_of_array_element_ty env ty))))
       else let data1 = Array.copy data in data1.(i) <- x; !: (data1,dflt,ty))),
  DocAbove);

  MLCode(Pred("coq.list->parray",
    CIn(closed_ground_term,"Default",
    CIn(B.listC closed_ground_term,"L",
    Out(Rocq_elpi_utils.parray,"A",
    Read(global, "Builds a primitive array from L with default Default. Raises an error if Default or any element of L is not a primitive value, or if they don't all share the same kind.")))),
    (fun default l _ ~depth _ _ state ->
       let sigma = get_sigma state in
       if not (is_valid_primitive_value sigma default) then
         elpi_type_error "coq.list->parray: Default is not a ground, closed, primitive value (uint63/float64/pstring, or an array thereof)"
       else if not (List.for_all (is_valid_primitive_value sigma) l) then
         elpi_type_error "coq.list->parray: an element of L is not a ground, closed, primitive value (uint63/float64/pstring, or an array thereof)"
       else
         let ty = classify_primitive_value sigma default in
         if List.for_all (fun x -> classify_primitive_value sigma x = ty) l
         then !: (Array.of_list l, default, ty)
         else elpi_type_error "coq.list->parray: not all elements of L share the same type as Default")),
  DocAbove);

  MLCode(Pred("coq.parray->list",
    In(Rocq_elpi_utils.parray,"A",
    COut(B.listC closed_ground_term,"L",
    Read(global, "L is the list of elements of A, in order."))),
    (fun (data,_,_) _ ~depth _ _ state -> !: (Array.to_list data))),
  DocAbove);

  LPCode {|
% %%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% API for extra logical objects
% %%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%|};

  LPDoc "-- Databases (TC, CS, Coercions) ------------------------------------";

  MLDataC cs_pattern;
  MLDataC cs_instance;

  MLCode(Pred("coq.CS.declare-instance",
    In(gref, "GR",
    Full(global, {|Declares GR as a canonical structure instance.
Supported attributes:
- @local! (default: false)|})),
  (fun gr ~depth { options } _ -> grab_global_env "coq.CS.declare-instance" (fun state ->
     Canonical.declare_canonical_structure ?local:options.local gr;
    Univ.ContextSet.empty, state, (), []))),
  DocAbove);

  MLCode(Pred("coq.CS.db",
    COut(CConv.(!>>) list cs_instance, "Db",
    Read(global,"reads all instances")),
  (fun _ ~depth _ _ _ ->
     !: (Structures.CSTable.(entries ())))),
  DocAbove);

  MLCode(Pred("coq.CS.db-for",
    In(B.unspec gref, "Proj",
    CIn(B.unspecC cs_pattern, "Value",
    COut(CConv.(!>>) list cs_instance, "Db",
    Read(global,"reads all instances for a given Projection or canonical Value, or both")))),
  (fun proj value _ ~depth _ _ state ->
    let env = get_global_env state in
    let sigma = get_sigma state in
    let open Structures in
    (* This comes from recordops, it should be exported *)
     match proj, value with
     | B.Unspec, B.Unspec -> !: (CSTable.entries ())
     | B.Given p, B.Unspec ->
         !: (cs_entries_for_proj env p)
     | B.Unspec, B.Given v ->
         !: (CSTable.entries () |> List.filter (fun { CSTable.value = v1 } -> ValuePattern.equal env v v1))
     | B.Given p, B.Given v ->
         try
           let _, { CanonicalSolution.constant } = CanonicalSolution.find env sigma (p,v) in
           !: [{ CSTable.projection = p; value = v; solution = fst @@ EConstr.destRef sigma constant }]
         with Not_found -> !: [])),
  DocAbove);

  MLCode(Pred("coq.CS.canonical-projection?",
    In(constant, "Projection",
    Read (global, "Tells if the projection can be used for CS inference.")),
    (fun c ~depth _ _ state ->
      let env = get_global_env state in
      match c with
      | Variable _ -> raise No_clause
      | Constant c ->
        try 
          (* TODO: this can be optimized with ad-hoc API in rocq *)
          (* here we look twice for env to get some partial information from c *)
          (* we could have: Structures.Structure.is_canon_proj : Names.Constant.t -> bool *)
          let s = (find_structure_from_projection env c) in
          let n = Structures.Structure.projection_number env c in 
          if (List.nth s.projections n).proj_canonical then ()
          else raise No_clause
        with Not_found -> raise No_clause)),
  DocAbove);

  MLCode(Pred("coq.TC.declare-class",
    In(gref, "GR",
    Full(global, {|Declare GR as a type class|})),
  (fun gr ~depth { options } _ -> grab_global_env "coq.TC.declare-class" (fun state ->
     (* CAVEAT: declare_existing_class creates the new class but methods are not added *)
     Record.declare_existing_class gr;
     Univ.ContextSet.empty, state, (), []))),
  DocAbove);

  MLCode(Pred("coq.elpi.toposort",
    In(B.list (pair (B.poly "A") (B.list (B.poly "A"))), "Graph",
    Out(B.list (B.poly "A"), "Nodes in toposort order",
    Read(global,"takes a graph and returns the nodes in topological order"))),
  (fun graph _ ~depth { options } _ _ ->
    let graph = Rocq_elpi_graph.Graph.build graph in
    let topo_sort = Rocq_elpi_graph.Graph.topo_sort graph in
    (* Rocq_elpi_graph.Graph.print string_of_int graph; *)
    !: topo_sort)),
  DocAbove);

  MLData tc_instance;

  MLCode(Pred("coq.TC.declare-instance",
    In(gref, "GR",
    In(int,  "Priority",
    Full(global, {|Declare GR as a Global type class instance with Priority.
Supported attributes:
- @global! (default: true)|}))),
  (fun gr priority ~depth { options } _ -> grab_global_env "coq.TC.declare-instance" (fun state ->
     let global = hint_locality options in
     let hint_priority = Some priority in
     Classes.existing_instance global gr
          (Some { Hints.empty_hint_info with Typeclasses.hint_priority });
     Univ.ContextSet.empty, state, (), []))),
  DocAbove);

  MLCode(Pred("coq.TC.db",
    Out(list tc_instance, "Instances",
    Read(global, "reads all type class instances")),
  (fun _ ~depth { env } _ state ->
    let sigma = get_sigma state in
    let x = Typeclasses.typeclasses () in
    let classes = List.map (fun x -> x.Typeclasses.cl_impl) x in
    !: (classes |> List.map (get_instances env sigma) |> List.concat))),
  DocAbove);

  MLCode(Pred("coq.TC.db-tc",
    Out(list gref, "TypeClasses",
    Easy "reads all type classes"),
  (fun _ ~depth -> !: (
    let x = Typeclasses.typeclasses () in
    let l = List.map (fun x -> x.Typeclasses.cl_impl) x in
    l))),
  DocAbove);

  MLCode(Pred("coq.TC.db-for",
    In(gref, "GR",
    Out(list tc_instance,  "InstanceList",
    Read (global, "reads all instances of the given class GR. Instances are in their precedence order."))),
  (fun gr _ ~depth { env } _ state -> !: (get_instances env (get_sigma state) gr))),
  DocAbove);

  MLCode(Pred("coq.TC.get-inst-prio",
    In(gref, "ClassGR",
    In(gref, "InstGR",
    Out(int, "InstPrio",
    Read (global, "reads the priority of an instance")))),
    (fun class_gr inst_gr _ ~depth { env } _ state ->
      !: (get_instance_prio env class_gr inst_gr))),
  DocAbove);

  MLCode(Pred("coq.TC.class?",
    In(gref, "GR",
    Read (global, "checks if GR is a class")),
  (fun gr ~depth { env } _ _ ->
     if tc_is_class env gr then () else raise Pred.No_clause)),
  DocAbove);

  MLData class_;
  MLData coercion;

  MLCode(Pred("coq.coercion.declare",
    In(coercion, "C",
    Full (global,{|Declares C = (coercion GR NParams From To) as a coercion From >-> To.
NParams can always be omitted, since it is inferred.
|}^ (* , but if passed it will be checked to be the correct value. TODO needs https://github.com/coq/coq/pull/13902 Coq 8.14 *)
{|If From or To is unspecified, then the endpoints are inferred.
|}^ (* , but if one of the two it is passed it will be checked to be the correct value. TODO needs https://github.com/coq/coq/pull/13902 Coq 8.14 *)
{|Supported attributes:
- @global! (default: false)
- @nonuniform! (default: false)
- @reversible! (default: false)|})),
  (fun (gr, _, source, target) ~depth { options } _ -> grab_global_env "coq.coercion.declare" (fun state ->
     let local = options.local <> Some false in
     let reversible = options.reversible = Some true in
     begin match source, target with
     | B.Given source, B.Given target ->
        let source = ComCoercion.class_of_global source in
        ComCoercion.try_add_new_coercion_with_target gr ~local
          ~reversible ~source ~target
     | _, _ ->
        ComCoercion.try_add_new_coercion gr ~local ~reversible
     end;
     Univ.ContextSet.empty, state, (), []))),
  DocAbove);

  MLCode(Pred("coq.coercion.db",
    Out(list coercion, "L",
    Read (global, "reads all declared coercions")),
  (fun _ ~depth { env } _ _ ->
    (* TODO: fix API in Coq *)
     let pats = Coercionops.inheritance_graph () in
     let coercions = pats |> CList.map_filter (function
       | (source,target),[c] ->
           Some(c.Coercionops.coe_value,
                B.Given c.Coercionops.coe_param,
                B.Given (src_class_of_class env source),
                B.Given target)
       | _ -> None) in
     !: coercions)),
  DocAbove);

  MLCode(Pred("coq.coercion.db-for",
    In(class_,"From",
    In(class_,"To",
    Out(list (pair gref int), "L",
    Easy ("L is a path From -> To")))),
  (fun source target _ ~depth ->
    try
      let path = Coercionops.lookup_path_between_class (source,target) in
      let coercions = path |> List.map (fun c ->
        c.Coercionops.coe_value, c.Coercionops.coe_param) in
      !: coercions
    with Not_found -> !: [])),
  DocAbove);

  LPCode {|% Deprecated, use coq.env.projections
func coq.CS.canonical-projections inductive -> list (option constant).
coq.CS.canonical-projections I L :-
  coq.warning "elpi.deprecated" "elpi.canonical-projections" "use coq.env.projections in place of coq.CS.canonical-projections",
  coq.env.projections I L.
|};

  LPDoc "-- Coq's Hint DB -------------------------------------";
  LPDoc {|Locality of hints is a delicate matter since the Coq default
is, in some cases, to make an hint active even if the module it belongs
to is not imported (just merely required, which can happen transitively).
Coq is aiming at changing the default to #[export], that makes an
hint active only when its enclosing module is imported. See:
https://coq.discourse.group/t/change-of-default-locality-for-hint-commands-in-coq-8-13/1140

This old behavior is available via the @global! flag, but is discouraged.
|};

  MLData mode;

  MLCode(Pred("coq.hints.add-mode",
    In(gref, "GR",
    In(hint_db, "DB",
    In(B.list mode, "Mode",
    Full(global, {|Adds a mode declaration to DB about GR.
Supported attributes:|} ^ hint_locality_doc)))),
  (fun gr (db,_) mode ~depth:_ {options} _ -> grab_global_env "coq.hints.add-mode" (fun state ->
     let locality = hint_locality options in
     Hints.add_hints ~locality [db] (Hints.HintsModeEntry(gr,mode));
     Univ.ContextSet.empty, state, (), []
    ))),
  DocAbove);

  MLCode(Pred("coq.hints.modes",
    In(gref, "GR",
    In(hint_db, "DB",
    Out(B.list (B.list mode), "Modes",
    Read(global, {|Gets all the mode declarations in DB about GR|})))),
  (fun gr (_,db) _ ~depth:_ { env } _ _ ->
     try !: (hint_mode env gr db)
     with Not_found ->
       !: []
    )),
  DocAbove);

  MLCode(Pred("coq.hints.set-opaque",
    In(constant, "C",
    In(hint_db, "DB",
    In(B.bool, "Opaque",
    Full(global,{|Like Hint Opaque C : DB (or Hint Transparent, if the boolean is ff).
Supported attributes:|} ^ hint_locality_doc)))),
  (fun c (db,_) opaque ~depth:_ {options} _ -> grab_global_env "coq.hints.set-opaque" (fun state ->
    let locality = hint_locality options in
    let transparent = not opaque in
    let r = eval_of_constant c in
     Hints.add_hints ~locality [db] Hints.(HintsTransparencyEntry(HintsReferences [r],transparent));
     Univ.ContextSet.empty, state, (), []
    ))),
  DocAbove);

  MLCode(Pred("coq.hints.opaque",
    In(constant, "C",
    In(hint_db, "DB",
    Out(B.bool, "Opaque",
    Easy {|Reads if constant C is opaque (tt) or transparent (ff) in DB|}))),
  (fun c (_,db) _ ~depth:_ ->
     let tr = Hints.Hint_db.transparent_state db in
     match c with
     | Variable v -> !: (not @@ TransparentState.is_transparent_variable tr v)
     | Constant c -> !: (not @@ TransparentState.is_transparent_constant tr c))),
  DocAbove);

  MLCode(Pred("coq.hints.add-resolve",
  In(gref, "GR",
  In(hint_db, "DB",
  In(B.unspec B.int, "Priority",
  CIn(B.unspecC closed_term, "Pattern",
  Full(global,{|Like Hint Resolve GR | Priority Pattern : DB.
Supported attributes:|} ^ hint_locality_doc))))),
(fun gr (db,_) priority pattern ~depth:_ {env;options} _ -> grab_global_env "coq.hints.add-resolve" (fun state ->
  let locality = hint_locality options in
  let hint_priority = unspec2opt priority in
  let sigma = get_sigma state in
  let hint_pattern = unspec2opt pattern |> Option.map (Rocq_elpi_utils.detype_to_pattern env sigma) in
  let info = { Typeclasses.hint_priority; hint_pattern } in
   Hints.add_hints ~locality [db] Hints.(Hints.HintsResolveEntry[info, true, hint_globref gr]);
   Univ.ContextSet.empty, state, (), []
  ))),
DocAbove);


  LPDoc "-- Coq's notational mechanisms -------------------------------------";

  MLData implicit_kind;

  MLCode(Pred("coq.arguments.implicit",
    In(gref,"GR",
    Out(list (list implicit_kind),"Imps",
    Easy "reads the implicit arguments declarations associated to a global reference. See also the [] and {} flags for the Arguments command.")),
  (fun gref _ ~depth ->
    !: (List.map (fun (_,x) -> List.map implicit_kind_of_status x)
          (Impargs.extract_impargs_data (Impargs.implicits_of_global gref))))),
  DocAbove);

  MLCode(Pred("coq.arguments.set-implicit",
    In(gref,"GR",
    In(list (list (B.unspec implicit_kind)),"Imps",
    Full(global,
{|sets the implicit arguments declarations associated to a global reference.
Unspecified means explicit.
See also the [] and {} flags for the Arguments command.
Supported attributes:
- @global! (default: false)|}))),
  (fun gref imps ~depth {options} _ -> grab_global_env "coq.arguments.set-implicit" (fun state ->
     let local = options.local <> Some false in
     let imps = imps |> List.(map (map (function
       | B.Unspec -> Anonymous, Glob_term.Explicit
       | B.Given x -> Anonymous, x))) in
     Impargs.set_implicits local gref imps;
     Univ.ContextSet.empty, state, (), []))),
  DocAbove);

  MLCode(Pred("coq.arguments.set-default-implicit",
    In(gref,"GR",
    Full(global,
{|sets the default implicit arguments declarations associated to a global reference.
See also the "default implicits" flag to the Arguments command.
Supported attributes:
- @global! (default: false)|})),
  (fun gref ~depth { options } _ -> grab_global_env "coq.arguments.set-default-implicit" (fun state ->
     let local = options.local <> Some false in
     Impargs.declare_implicits local gref;
     Univ.ContextSet.empty, state, (), []))),
  DocAbove);

  MLCode(Pred("coq.arguments.name",
    In(gref,"GR",
    Out(list (option id),"Names",
    Read (global, "reads the Names of the arguments of a global reference. See also the (f (A := v)) syntax."))),
  (fun gref _ ~depth { env } _ _ ->
    let open Name in
    !: (try arguments_names env gref
            |> List.map (function Name x -> Some (Id.to_string x) | _ -> None)
        with Not_found -> []))),
  DocAbove);

  MLCode(Pred("coq.arguments.set-name",
    In(gref,"GR",
    In(list (option id),"Names",
    Full(global,
{|sets the Names of the arguments of a global reference.
See also the :rename flag to the Arguments command.
Supported attributes:
- @global! (default: false)|}))),
  (fun gref names ~depth { options } _ -> grab_global_env "coq.arguments.set-name" (fun state ->
     let local = options.local <> Some false in
     let names = names |> List.map (function
       | None -> Names.Name.Anonymous
       | Some x -> Names.(Name.Name (Id.of_string x))) in
     Arguments_renaming.rename_arguments local gref names;
     Univ.ContextSet.empty, state, (), []))),
  DocAbove);

  MLData scope_depth;

  MLCode(Pred("coq.arguments.scope",
    In(gref,"GR",
    Out(list (list (pair scope_depth id)),"Scopes",
    Read (global,
{|reads the notation scope of the arguments of a global reference.
shallow is written %_scope in Rocq whereas deep is written %scope.
See also the %_scope and %scope modifiers for the Arguments command|}))),
  (fun gref _ ~depth { env } _ _ ->
    let tr (d, sc) = match d with
      | Constrexpr.DelimOnlyTmpScope -> Shallow, sc
      | Constrexpr.DelimUnboundedScope -> Deep, sc in
    !: (List.map (List.map tr) (find_arguments_scope env gref)))),
  DocAbove);

  MLCode(Pred("coq.arguments.set-scope",
    In(gref,"GR",
    In(list (list (pair scope_depth id)),"Scopes",
    Full(global,
{|sets the notation scope of the arguments of a global reference.
Scope can be a scope name or its delimiter.
shallow is written %_scope in Rocq whereas deep is written %scope.
See also the %_scope and %scope modifiers for the Arguments command.
Supported attributes:
- @global! (default: false)|}))),
  (fun gref scopes ~depth { options } _ -> grab_global_env "coq.arguments.set-scope" (fun state ->
     let local = options.local <> Some false in
     declare_arguments_scope local gref scopes;
     Univ.ContextSet.empty, state, (), []))),
  DocAbove);

  MLData simplification_strategy;

  MLCode(Pred("coq.arguments.simplification",
    In(gref,"GR",
    Out(option simplification_strategy,"Strategy",
    Easy "reads the behavior of the simplification tactics. Positions are 0 based. See also the ! and / modifiers for the Arguments command")),
  (fun gref _ ~depth ->
    let flags = match gref with
      | ConstRef c -> Reductionops.ReductionBehaviour.get c
      | _ -> None
    in
    !: flags)),
  DocAbove);

  MLCode(Pred("coq.arguments.set-simplification",
    In(gref,"GR",
    In(simplification_strategy, "Strategy",
    Full(global,
{|sets the behavior of the simplification tactics.
Positions are 0 based.
See also the ! and / modifiers for the Arguments command.
Supported attributes:
- @global! (default: false)|}))),
  (fun gref strategy ~depth { options } _ -> grab_global_env "coq.arguments.set-simplification" (fun state ->
     match gref with
     | ConstRef gref ->
       let local = options.local <> Some false in
       compat_reduction_behavior_set ~local gref strategy;
       Univ.ContextSet.empty, state, (), []
     | _ -> err Pp.(str "set-simplification must be called on constant")))),
  DocAbove)

  ] @ compat_reset_simplification @ elaboration_builtins @ [

  MLCode(Pred("coq.locate-abbreviation",
    In(id, "Name",
    Out(abbreviation, "Abbreviation",
    Easy "locates an abbreviation.  It's a fatal error if Name cannot be located.")),
  (fun s _ ~depth ->
    let qualid = Libnames.qualid_of_string s in
    let sd =
      try Nametab.locate_abbreviation qualid
      with Not_found -> err Pp.(str "Abbreviation not found: " ++ Libnames.pr_qualid qualid) in
    !:sd)),
  DocAbove);

  MLData abbreviation;

  MLCode(Pred("coq.notation.add-abbreviation",
    In(id,"Name",
    In(int,"Nargs",
    CIn(closed_term,"Body",
    In(flag "bool","OnlyParsing",
    Out(abbreviation, "Abbreviation",
    Full(global, {|Declares an abbreviation Name with Nargs arguments.
The term must begin with at least Nargs "fun" nodes whose domain is ignored, eg (fun _ _ x\ fun _ _ y\ app[global "add",x,y]).
Supported attributes:
- @deprecated! (default: not deprecated)
- @warn! (default: no warning)
- @global! (default: false)|})))))),
  (fun name nargs term onlyparsing _ ~depth { env; options } _ -> grab_global_env "coq.notation.add-abbreviation" (fun state ->
       let sigma = get_sigma state in
       let strip_n_lambas nargs env term =
       let rec aux vars nenv env n t =
         if n = 0 then List.rev vars, nenv, env, t
         else match EConstr.kind sigma t with
         | Constr.Lambda(name,ty,t) ->
             let name, id =
                match name with
               | { Context.binder_name = Names.Name.Name id; _ } ->
                 let id = Id.of_string_soft (Printf.sprintf "_elpi_ctx_entry_%d_was_%s_" n (Id.to_string id)) in
                 { name with Context.binder_name = Names.Name.Name id }, id
               | _ ->
                 let id = Id.of_string_soft (Printf.sprintf "_elpi_ctx_entry_%d_" n) in
                 { name with Context.binder_name = Names.Name.Name id }, id
             in
             let nenv, vars =
               { nenv with Notation_term.ninterp_var_type =
                   Id.Map.add id (Notation_term.NtnInternTypeAny None)
                     nenv.Notation_term.ninterp_var_type },
               (id, ntn_type_var_constr) :: vars in
             let env = EConstr.push_rel (Context.Rel.Declaration.LocalAssum(name,ty)) env in
             aux vars nenv env (n-1) t
         | _ ->
             elpi_type_error
               (Printf.sprintf "coq.notation.add-abbreviation: term with %d more lambdas expected" n)
         in
         let vars = [] in
         let nenv = empty_notation_interp_env in
         aux vars nenv env nargs term
     in
     let local = locality_of_options options in
     let onlyparsing = (onlyparsing = B.Given true) in
     let name = Id.of_string name in
     let vars, nenv, env, body = strip_n_lambas nargs env term in
     let gbody = Rocq_elpi_utils.detype env sigma body in
     let pat, _ = Notation_ops.notation_constr_of_glob_constr nenv gbody in
     let warns = warns_of_options options in
     abbreviation_declare ~local ~onlyparsing warns name (vars,pat);
     let loc = to_coq_loc @@ State.get Rocq_elpi_builtins_synterp.invocation_site_loc state in
     Dumpglob.dump_definition (CAst.make ~loc name) false "abbrev";
     let qname = Libnames.qualid_of_string (Id.to_string name) in
     match Nametab.locate_extended qname with
     | Globnames.TrueGlobal _ -> assert false
     | Globnames.Abbrev sd -> Univ.ContextSet.empty, state, !: sd, []))),
  DocAbove);

  MLCode(Pred("coq.notation.abbreviation",
    In(abbreviation,"Abbreviation",
    In(B.list (B.poly "term"),"Args",
    Out(B.poly "term","Body",
    Full(global, "Unfolds an abbreviation")))),
  (fun sd arglist _ ~depth {env} _ state ->
    let args, _ = abbreviation_find_interp sd in
    let nargs = List.length args in
    let argno = List.length arglist in
    if nargs > argno then
      err Pp.(str"coq.notation.abbreviation: abbreviation " ++
        Names.Label.print (Names.KerName.label sd) ++ str " expects " ++
        int nargs ++ str " arguments but was given " ++ int argno);
    let open Constrexpr in
    let binders, vars = List.split (CList.init nargs (fun i ->
      let name = Rocq_elpi_glob_quotation.mk_restricted_name i in
      let lname = CAst.make @@ Name.Name (Id.of_string name) in
      mkCLocalAssum [lname] (Default Glob_term.Explicit) (CAst.make @@ CHole(None)),
      (CAst.make @@ CRef(Libnames.qualid_of_string name,None), None))) in
    let eta = CAst.(make @@ CLambdaN(binders,make @@ CApp(make @@ CRef(Libnames.qualid_of_string (KerName.to_string sd),None),vars))) in
    let sigma = get_sigma state in
    let geta = Constrintern.intern_constr env sigma eta in
    let base = Option.get @@ State.get base state in
    let loc = to_coq_loc @@ State.get Rocq_elpi_builtins_synterp.invocation_site_loc state in
    let teta = Rocq_elpi_glob_quotation.runtime_gterm2lp ~loc ~base ~depth geta state in
    let t =
      let rec aux ~depth n t =
        if n = 0 then t
        else match Rocq_elpi_HOAS.is_lam ~depth t with
        | Some(_,bo) -> E.mkLam (aux ~depth:(depth+1) (n-1) bo)
        | None -> CErrors.anomaly Pp.(str"coq.notation.abbreviation")
      in
        aux ~depth nargs teta in
    state, !: (U.beta ~depth t arglist), []
  )),
  DocAbove);

  MLCode(Pred("coq.notation.abbreviation-body",
    In(abbreviation,"Abbreviation",
    Out(B.int,"Nargs",
    Out(B.poly "term","Body",
    Full(global, "Retrieves the body of an abbreviation")))),
  (fun sd _ _ ~depth {env} _ state ->
    let args, _ = abbreviation_find_interp sd in
    let nargs = List.length args in
    let open Constrexpr in
    let binders, vars = List.split (CList.init nargs (fun i ->
      let name = Rocq_elpi_glob_quotation.mk_restricted_name i in
      let lname = CAst.make @@ Name.Name (Id.of_string name) in
      mkCLocalAssum [lname] (Default Glob_term.Explicit) (CAst.make @@ CHole(None)),
      (CAst.make @@ CRef(Libnames.qualid_of_string name,None), None))) in
    let eta = CAst.(make @@ CLambdaN(binders,make @@ CApp(make @@ CRef(Libnames.qualid_of_string (KerName.to_string sd),None),vars))) in
    let sigma = get_sigma state in
    let geta = Constrintern.intern_constr env sigma eta in
    let base = Option.get @@ State.get base state in
    let loc = to_coq_loc @@ State.get Rocq_elpi_builtins_synterp.invocation_site_loc state in
    let teta = Rocq_elpi_glob_quotation.runtime_gterm2lp ~loc ~base ~depth geta state in
    state, !: nargs +! teta, []
  )),
  DocAbove);

  MLCode(Pred("coq.parse.argument",
    In(B.string,"S",
    In(B.bool,"Raw",
    In(id,"Scope",
    Out(B.poly "argument","Arg",
    Out(B.diagnostic,"Diagnostic",
    Full(proof_context, {|parses S as an argument of an Elpi command.
Examples of S are "3", "foo", "(f x)" or "Definition d := t".
If Raw is tt, Arg is in raw format (see the #[arguments(raw)]
attribute), otherwise it is elaborated.
Terms in parentheses are interpreted in the notation Scope, given
by name or delimiter ("" for none).
Variables bound in the Elpi context can be used.
If parsing or elaboration fails, Diagnostic is (error Msg) and Arg
is not assigned.
Limitations:
- Scope only applies to terms in parentheses, not to the terms
  inside declarations (e.g. Definition), and it must have a
  delimiting key;
- elaborated (Raw = ff) Inductive and Record declarations are
  interpreted in the global environment, hence they cannot
  refer to variables bound in the Elpi context;
- only available in the interp phase.|})))))),
  (fun s raw scope _ _ ~depth proof_context csts state ->
    try
      let arg = parse_cmd_arg s in
      let arg = cmd_arg_in_scope scope arg in
      let env = proof_context.env in
      let sigma = get_sigma state in
      let arg = Rocq_elpi_arg_HOAS.Cmd.glob (empty_glob_sign env) arg in
      let arg = Rocq_elpi_arg_HOAS.Cmd.interp (Ltac_plugin.Tacinterp.default_ist ()) env sigma arg in
      let state, t, gls = cmd_arg.CConv.embed ~depth proof_context csts state { raw; arg } in
      state, !: t +! B.mkOK, gls
    with e when CErrors.noncritical e ->
      let e = Exninfo.capture e in
      let error = string_of_ppcmds proof_context.options @@ CErrors.iprint_no_report e in
      state, ?: None +! B.mkERROR error, [])),
  DocAbove);

  MLCode(Pred("coq.notation.add-abbreviation-for-tactic",
    In(B.string,"Name",
    In(B.string,"TacticName",
    CIn(CConv.(!>>) B.list tactic_arg,"FixedArgs",
    Full(proof_context, {|Declares a parsing rule similar to
  Notation Name X1..Xn := ltac:(elpi TacticName FixedArgs (X1)..(Xn))
so that Name can be used in the middle of a term to invoke an
elpi tactic. While FixedArgs can contain str, int, and trm all
other arguments will necessarily be terms, and their number is
not fixed (the user can pass as many as he likes).
The tactic receives as the elpi.loc attribute the precise location
at which the term is written (unlike if a regular abbreviation was
declared by hand).
A call to coq.notation.add-abbreviation-for-tactic TacName TacName []
is equivalent to Elpi Export TacName.|})))),
    (fun name tacname more_args ~depth { options} _ -> grab_global_env "coq.notation.add-abbreviation-for-tactic" (fun state ->
      let sigma = get_sigma state in
      let env = get_global_env state in
      let tac_fixed_args = more_args |> List.map (function
        | Rocq_elpi_arg_HOAS.Cint n -> Rocq_elpi_arg_HOAS.Tac.Int n
        | Rocq_elpi_arg_HOAS.Cstr s -> Rocq_elpi_arg_HOAS.Tac.String s
        | Rocq_elpi_arg_HOAS.Ctrm t -> Rocq_elpi_arg_HOAS.Tac.Term (Rocq_elpi_utils.detype env sigma t,None)
        | Rocq_elpi_arg_HOAS.CLtac1 _ -> nYI "tactic notation with LTac1 argument") in
      let abbrev_name = Rocq_elpi_utils.string_split_on_char '.' name in
      let tac_name = Rocq_elpi_utils.string_split_on_char '.' tacname in
      Lib.add_leaf @@ inAbbreviationForTactic { abbrev_name; tac_name; tac_fixed_args};
      Univ.ContextSet.empty, state, (), []))),
    DocAbove);

  MLData Rocq_elpi_builtins_synterp.attribute_value;
  MLData Rocq_elpi_builtins_synterp.attribute;

  LPDoc "-- Coq's pretyper ---------------------------------------------------";

  MLCode(Pred("coq.sigma.print",
    Read(raw_ctx, "Prints Coq's Evarmap and the mapping to/from Elpi's unification variables"),
    (fun ~depth hyps constraints state ->
      let state, _, _, _ = get_current_env_sigma ~depth hyps constraints state in
      Feedback.msg_notice Pp.(
        str (Format.asprintf "%a" API.RawPp.constraints constraints));
      Feedback.msg_notice Pp.(str (show_coq_engine ~with_univs:false state));
      Feedback.msg_notice Pp.(str (show_coq_elpi_engine_mapping state));
      ())),
  DocAbove);

  MLCode(Pred("coq.typecheck",
    CIn(term,  "T",
    CInOut(B.ioargC term, "Ty",
    InOut(B.ioarg B.diagnostic, "Diagnostic",
    Full (proof_context,
{|typchecks a term T returning its type Ty. If Ty is provided, then
the inferred type is unified (see unify-leq) with it.
Universe constraints are put in the constraint store.|})))),
  (fun t ety diag ~depth proof_context _ state ->
     try
       let sigma = get_sigma state in
       let (sigma, conv_pbs) = Evd.extract_all_conv_pbs sigma in
       let sigma, ty = Typing.type_of proof_context.env sigma t in
       let sigma, r = match ety with
       | Data ety ->
           let sigma = Evarconv.unify proof_context.env sigma ~with_ho:true Conversion.CUMUL ty ety in
           sigma, ?: None +! B.mkOK
       | NoData ->
           let flags = Evarconv.default_flags_of TransparentState.full in
           let sigma = Evarconv.solve_unif_constraints_with_heuristics ~flags ~with_ho:true proof_context.env sigma in
           sigma, !: ty +! B.mkOK
       in let sigma = List.fold_left (fun sigma conv_pb -> Evd.add_conv_pb conv_pb sigma) sigma conv_pbs in
       let state, assignments = set_current_sigma ~depth state sigma in
       state, r, assignments
     with Pretype_errors.PretypeError (env, sigma, err) as e ->
       match diag with
       | Data B.OK ->
          (* optimization: don't print the error if caller wants OK *)
          raise No_clause
       | _ ->
          let error = string_of_pretype_error proof_context.options e env sigma err in
          state, ?: None +! B.mkERROR error, [])),
  DocAbove);

  MLCode(Pred("coq.typecheck-ty",
    CIn(term,  "Ty",
    CInOut(B.ioargC sort, "U",
    InOut(B.ioarg B.diagnostic, "Diagnostic",
    Full (proof_context,
{|typchecks a type Ty returning its universe U. If U is provided, then
the inferred universe is unified (see unify-leq) with it.
Universe constraints are put in the constraint store.|})))),
  (fun ty es diag ~depth proof_context _ state ->
     try
       let sigma = get_sigma state in
       let (sigma, conv_pbs) = Evd.extract_all_conv_pbs sigma in
       let sigma, s = Typing.sort_of proof_context.env sigma ty in
       let sigma, r = match es with
       | Data es ->
           let sigma = Evarconv.unify proof_context.env sigma ~with_ho:true Conversion.CUMUL (EConstr.mkSort s) (EConstr.mkSort (EConstr.ESorts.make es)) in
           sigma, !: es +! B.mkOK
       | NoData ->
           let flags = Evarconv.default_flags_of TransparentState.full in
           let sigma = Evarconv.solve_unif_constraints_with_heuristics ~flags ~with_ho:true proof_context.env sigma in
           sigma, !: (EConstr.ESorts.kind sigma s) +! B.mkOK
       in let sigma = List.fold_left (fun sigma conv_pb -> Evd.add_conv_pb conv_pb sigma) sigma conv_pbs in
       let state, assignments = set_current_sigma ~depth state sigma in
       state, r, assignments
     with Pretype_errors.PretypeError (env, sigma, err) as e ->
       match diag with
       | Data B.OK ->
          (* optimization: don't print the error if caller wants OK *)
          raise No_clause
       | _ ->
          let error = string_of_pretype_error proof_context.options e env sigma err in
          state, ?: None +! B.mkERROR error, [])),
  DocAbove);

  MLCode(Pred("coq.typecheck-relevance",
    CIn(term, "T",
    COut(term, "T1",
    Read (proof_context,
{|recomputes by retyping the relevance
mark of every binder of T: binders whose type lives in SProp become
irrelevant, the others relevant. A binder whose type does not retype
keeps the mark it has. The kernel checks these marks, so a term
assembled by hand rather than obtained from elaboration may need this.|}))),
  (fun t _ ~depth proof_context _ state ->
     !: (retype_relevance_of_binders proof_context.env (get_sigma state) t))),
  DocAbove);

  MLCode(Pred("coq.unify-eq",
    CIn(term, "A",
    CIn(term, "B",
    InOut(B.ioarg B.diagnostic, "Diagnostic",
    Full (proof_context, "unifies the two terms")))),
  (fun a b diag ~depth proof_context _ state ->
     let sigma = get_sigma state in
     try
       let sigma = Evarconv.unify proof_context.env sigma ~with_ho:true Conversion.CONV a b in
       let state, assignments = set_current_sigma ~depth state sigma in
       state, !: B.mkOK, assignments
     with Pretype_errors.PretypeError (env, sigma, err) as e ->
       match diag with
       | Data B.OK ->
          (* optimization: don't print the error if caller wants OK *)
          raise No_clause
       | _ ->
          let error = string_of_pretype_error proof_context.options e env sigma err in
          state, !: (B.mkERROR error), [])),
  DocAbove);

  MLCode(Pred("coq.unify-leq",
    CIn(term, "A",
    CIn(term, "B",
    InOut(B.ioarg B.diagnostic, "Diagnostic",
    Full (proof_context, "unifies the two terms (with cumulativity, if they are types)")))),
  (fun a b diag ~depth proof_context _ state ->
     let sigma = get_sigma state in
     try
       let sigma = Evarconv.unify proof_context.env sigma ~with_ho:true Conversion.CUMUL a b in
       let state, assignments = set_current_sigma ~depth state sigma in
       state, !: B.mkOK, assignments
     with Pretype_errors.PretypeError (env, sigma, err) as e ->
       match diag with
       | Data B.OK ->
          (* optimization: don't print the error if caller wants OK *)
          raise No_clause
       | _ ->
          let error = string_of_pretype_error proof_context.options e env sigma err in
          state, !: (B.mkERROR error), [])),
  DocAbove);

   MLCode(Pred("coq.elaborate-skeleton",
     CIn(term_skeleton,  "T",
     CInOut(B.ioargC_flex term,  "ETy",
     COut(term,  "E",
     InOut(B.ioarg B.diagnostic, "Diagnostic",
     Full (proof_context,{|elaborates T against the expected type ETy.
T is allowed to contain holes (unification variables) but these are
not assigned even if the elaborated term has a term in place of the
hole. Similarly universe levels present in T are disregarded.
Supported attributes:
- @keepunivs! (default false, do not disregard universe levels)
- @no-tc! (default false, do not infer typeclasses) |}))))),
  (fun gt ety _ diag ~depth proof_context _ state ->
    let flags = if proof_context.options.no_tc = Some true then {(Pretyping.default_inference_flags false) with  use_typeclasses = NoUseTC} else Pretyping.default_inference_flags false in
    try
      let sigma = get_sigma state in
      let ety_given, expected_type =
        match ety with
        | NoData -> `No, Pretyping.WithoutTypeConstraint
        | Data ety ->
            match EConstr.kind sigma ety with
            | Constr.Evar _ -> `NoUnify ety, Pretyping.WithoutTypeConstraint
            | _ -> `Yes, Pretyping.OfType ety
      in
      let sigma = Evd.push_future_goals sigma in
      let sigma, uj_val, uj_type =
        Pretyping.understand_tcc_ty ~flags proof_context.env sigma ~expected_type gt in
      let sigma = Evarconv.solve_unif_constraints_with_heuristics ~with_ho:true proof_context.env sigma in
      let _, sigma = Evd.pop_future_goals sigma in
      match ety_given with
      | `No ->
          let state, assignments = set_current_sigma ~depth state sigma in
          state, !: uj_type +! uj_val +! B.mkOK, assignments
      | `Yes ->
          let state, assignments = set_current_sigma ~depth state sigma in
          state, ?: None +! uj_val +! B.mkOK, assignments
      | `NoUnify ety ->
          let sigma = Evarconv.unify proof_context.env sigma ~with_ho:true Conversion.CUMUL uj_type ety in
          let state, assignments = set_current_sigma ~depth state sigma in
          state, ?: None +! uj_val +! B.mkOK, assignments
    with Pretype_errors.PretypeError (env, sigma, err) as e ->
       match diag with
       | Data B.OK ->
          (* optimization: don't print the error if caller wants OK *)
          raise No_clause
       | _ ->
          let error = string_of_pretype_error proof_context.options e env sigma err in
          state, ?: None +? None +! B.mkERROR error, [])),
  DocAbove);

   MLCode(Pred("coq.elaborate-ty-skeleton",
     CIn(term_skeleton,  "T",
     COut(sort, "U",
     COut(term,  "E",
     InOut(B.ioarg B.diagnostic, "Diagnostic",
     Full (proof_context,{|elaborates T expecting it to be a type of sort U.
T is allowed to contain holes (unification variables) but these are
not assigned even if the elaborated term has a term in place of the
hole. Similarly universe levels present in T are disregarded.
Supported attributes:
- @keepunivs! (default false, do not disregard universe levels)
- @no-tc! (default false, do not infer typeclasses)|}))))),
  (fun gt es _ diag ~depth proof_context _ state ->
    try
      let sigma = get_sigma state in
      let flags = if proof_context.options.no_tc = Some true then {(Pretyping.default_inference_flags false) with  use_typeclasses = NoUseTC} else Pretyping.default_inference_flags false in
      let expected_type = Pretyping.IsType in
      let sigma = Evd.push_future_goals sigma in
      let sigma, uj_val, uj_type =
        Pretyping.understand_tcc_ty ~flags proof_context.env sigma ~expected_type gt in
      let sigma = Evarconv.solve_unif_constraints_with_heuristics ~with_ho:true proof_context.env sigma in
      let _, sigma = Evd.pop_future_goals sigma in
      let sort = EConstr.ESorts.kind sigma @@ EConstr.destSort sigma uj_type in
      let state, assignments = set_current_sigma ~depth state sigma in
      state, !: sort +! uj_val +! B.mkOK, assignments
    with Pretype_errors.PretypeError (env, sigma, err) as e ->
       match diag with
       | Data B.OK ->
          (* optimization: don't print the error if caller wants OK *)
          raise No_clause
       | _ ->
          let error = string_of_pretype_error proof_context.options e env sigma err in
          state, ?: None +? None +! B.mkERROR error, [])),
  DocAbove);

  LPDoc "-- Coq's reduction flags    ------------------------------------";

  MLData reduction_kind;
  MLData reduction_flags;

  MLCode(Pred("coq.redflags.add",
    In(reduction_flags,"Flags",
    In(B.list reduction_kind,"Options",
    Out(reduction_flags,"NewFlags",
    Easy "Updates reduction Flags by adding Options"))),
    (fun f l _ ~depth ->
       let f = List.fold_left RedFlags.red_add f l in
       !: f)),
  DocAbove);

  MLCode(Pred("coq.redflags.sub",
    In(reduction_flags,"Flags",
    In(B.list reduction_kind,"Options",
    Out(reduction_flags,"NewFlags",
    Easy "Updates reduction Flags by removing Options"))),
    (fun f l _ ~depth ->
       let f = List.fold_left RedFlags.red_sub f l in
       !: f)),
  DocAbove);

  LPDoc "-- Coq's reduction machines ------------------------------------";

  MLCode(Pred("coq.reduction.lazy.whd",
    CIn(term,"T",
    COut(term,"Tred",
    Read(proof_context, {|Puts T in weak head normal form.
Supported attributes:
- @redflags! (default coq.redflags.all)|}))),
    (fun t _ ~depth proof_context constraints state ->
       let sigma = get_sigma state in
       let flags = Option.default RedFlags.all proof_context.options.redflags in
       let t = Reductionops.clos_whd_flags flags proof_context.env sigma t in
       !: t)),
  DocAbove);

  MLCode(Pred("coq.reduction.lazy.norm",
    CIn(term,"T",
    COut(term,"Tred",
    Read(proof_context, {|Puts T in normal form.
Supported attributes:
- @redflags! (default coq.redflags.all)|}))),
    (fun t _ ~depth proof_context constraints state ->
       let sigma = get_sigma state in
       let flags = Option.default RedFlags.all proof_context.options.redflags in
       let t = Reductionops.clos_norm_flags flags proof_context.env sigma t in
       !: t)),
  DocAbove);

  MLCode(Pred("coq.reduction.lazy.bi-norm",
    CIn(term,"T",
    COut(term,"Tred",
    Read(proof_context, "Puts T in normal form only reducing beta and iota redexes"))),
    (fun t _ ~depth proof_context constraints state ->
       let sigma = get_sigma state in
       let t = Reductionops.nf_betaiota proof_context.env sigma t in
       !: t)),
  DocAbove);

  MLCode(Pred("coq.reduction.cbv.norm",
    CIn(term,"T",
    COut(term,"Tred",
    Read(proof_context, {|Puts T in normal form using the call by value strategy.
Supported attributes:
- @redflags! (default coq.redflags.all)|}))),
    (fun t _ ~depth proof_context constraints state ->
       let sigma = get_sigma state in
       let flags = Option.default RedFlags.all proof_context.options.redflags in
       let t = Tacred.cbv_norm_flags flags ~strong:true proof_context.env sigma t in
       !: t)),
  DocAbove);

  MLCode(Pred("coq.reduction.vm.norm",
    CIn(term,"T",
    CIn(B.unspecC term,"Ty",
    COut(term,"Tred",
    Read(proof_context, "Puts T in normal form using [vm_compute]'s machinery. Its type Ty can be omitted (but is recomputed)")))),
    (fun t ty _ ~depth proof_context constraints state ->
       let sigma = get_sigma state in
       let sigma, ty =
         match ty with
         | B.Given ty -> sigma, ty
         | B.Unspec -> Typing.type_of proof_context.env sigma t in
       let t = Vnorm.cbv_vm proof_context.env sigma t ty in
       !: t)),
  DocAbove);

  MLCode(Pred("coq.reduction.native.norm",
    CIn(term,"T",
    CIn(B.unspecC term,"Ty",
    COut(term,"Tred",
    Read(proof_context, "Puts T in normal form using [native_compute]'s machinery. Its type Ty can be omitted (but is recomputed). Falls back to vm.norm if native compilation is not available.")))),
    (fun t ty _ ~depth proof_context constraints state ->
       let sigma = get_sigma state in
       let sigma, ty =
         match ty with
         | B.Given ty -> sigma, ty
         | B.Unspec -> Typing.type_of proof_context.env sigma t in
       let t =
         if (Environ.typing_flags proof_context.env).enable_native_compiler then
           Nativenorm.native_norm proof_context.env sigma t ty
         else
           Vnorm.cbv_vm proof_context.env sigma t ty in
       !: t)),
  DocAbove);

  MLCode(Pred("coq.reduction.native.available?",
    Easy "Is native compilation available on this system/configuration?",
    (fun ~depth:_ -> if not ((Global.typing_flags ()).enable_native_compiler) then raise No_clause)),
  DocAbove);

  LPCode {|% Deprecated, use coq.reduction.cbv.norm
func coq.reduction.cbv.whd_all term -> term.
coq.reduction.cbv.whd_all T R :-
  coq.warning "elpi.deprecated" "elpi.cbv-whd-all" "use coq.reduction.cbv.norm in place of coq.reduction.cbv.whd_all",
  coq.reduction.cbv.norm T R.
|};

  LPCode {|% Deprecated, use coq.reduction.vm.norm
func coq.reduction.vm.whd_all term, term -> term.
coq.reduction.vm.whd_all T TY R :-
  coq.warning "elpi.deprecated" "elpi.vm-whd-all" "use coq.reduction.vm.norm in place of coq.reduction.vm.whd_all",
  coq.reduction.vm.norm T TY R.
|};

  LPCode {|
func coq.reduction.lazy.whd_all term -> term.
coq.reduction.lazy.whd_all X Y :-
  @redflags! coq.redflags.all => coq.reduction.lazy.whd X Y.
|};

  MLCode(Pred("coq.reduction.eta-contract",
  CIn(term,"T",
  COut(term,"Tred",
  Read(proof_context, {|Removes all eta expansions from T|}))),
  (fun t _ ~depth proof_context constraints state ->
     let sigma = get_sigma state in
     let t = eta_contract proof_context.env sigma t in
     !: t)),
  DocAbove);

  LPDoc "-- Coq's conversion strategy tweaks --------------------------";

  MLData conversion_strategy;

  MLCode(Pred("coq.strategy.set",
    In(B.list constant, "CL",
    In(conversion_strategy, "Level",
    Full(global,"Sets the unfolding priority for all the constants in the list CL. See the command Strategy."))),
    (fun csts level ~depth:_ ctx _ -> grab_global_env "coq.strategy.set" (fun state ->
       let local = ctx.options.local = Some true in
       let csts = csts |> List.map eval_of_constant in
       Redexpr.set_strategy local [level, csts];
       Univ.ContextSet.empty, state, (), []))),
  DocAbove);

  MLCode(Pred("coq.strategy.get",
    In(constant, "C",
    Out(conversion_strategy, "Level",
    Read(global, "Gets the unfolding priority for C"))),
    (fun c _ ~depth:_ _ _ state ->
       let env = get_global_env state in
       let oracle = Environ.oracle env in
       let k = eval_of_constant c in
       !: (Conv_oracle.get_strategy oracle (eval_to_oeval k)))),
  DocAbove);

  LPDoc "-- Coq's tactics --------------------------------------------";

  MLData Rocq_elpi_arg_HOAS.tac;

  MLCode(Pred("coq.ltac.fail",
    In(B.unspec B.int,"Level",
    VariadicIn(Rocq_elpi_builtins_synterp.options, !> B.any, {|Interrupts the Elpi program and calls Ltac's fail Level Msg, where Msg is the printing of the remaining arguments. Level can be left unspecified and defaults to 0.
Supported attributes:
- @located! (default: none)|})),
   (fun level args ~depth (options : options) _constraints _state ->
     let pp = pp ~depth in
     let level = match level with B.Given x -> x | B.Unspec -> 0 in
     let msg =
       if args = [] then Pp.mt ()
       else Pp.(str (pp2string (P.list ~boxed:true pp " ") args)) in
     ltac_fail_err ?loc:options.located level msg)),
  DocAbove);

  MLCode(Pred("coq.ltac.collect-sealed-goals",
    CIn(failsafe_term, "T",
    Out(list sealed_goal, "Goals",
    Out(list sealed_goal, "ShelvedGoals",
    Full(proof_context, {|
Turns the holes in T into Goals.
Goals are closed with nablas.
ShelvedGoals are goals which can be solved by side effect (they occur
in the type of the other goals).
The order of Goals is given by the traversal order of EConstr.fold (a
fold_left over the terms, letin body comes before the type).
|})))),
    (fun proof _ shelved ~depth proof_context constraints state ->
      let shelved_subgoals, subgoals = goals_of_term state proof_context proof in
      let shelved =
        match shelved with
        | Keep -> Some shelved_subgoals
        | Discard -> None in
      state, !: subgoals +? shelved, []
    )),
    DocAbove);

  LPCode {|
func coq.ltac.collect-goals term -> list sealed-goal, list sealed-goal.
coq.ltac.collect-goals T GA GB :- coq.ltac.collect-sealed-goals T GA GB.
|};

  MLCode(Pred("coq.ltac.collect-simple-goals",
    CIn(failsafe_term, "T",
    COut(B.listC goal', "Goals",
    Out(list sealed_goal, "ShelvedGoals",
    Full(proof_context, {|Like coq.ltac.collect-sealed-goals turns the holes in T into
Goals but fails if the goals do not live in the current proof context.
|})))),
    (fun proof _ shelved ~depth proof_context constraints state ->
      let shelved_subgoals, subgoals = goals_of_term state proof_context proof in
      let shelved =
        match shelved with
        | Keep -> Some shelved_subgoals
        | Discard -> None in
      (* TODO FIXME *)
      let subgoals = List.map (fun evar -> {
          caller = Some (API.RawOpaqueData.of_string "collect-simple-goals");
          proof_context; evar; tac_args = [] })
        subgoals in
      state, !: subgoals +? shelved, []
    )),
    DocAbove);


  MLCode(Pred("coq.ltac.call-mltac",
    In(B.string, "PluginName",
    In(B.string, "BlockName",
    In(B.int, "BlockIndex",
    CIn(goal, "G",
    Out(list sealed_goal,"GL",
    InOut(B.ioarg B.diagnostic, "Diagnostic",
    Full(raw_ctx, {|Calls OCaml code bound via TACTIC EXTEND. For example the
OCaml code for lia looks like:

  DECLARE PLUGIN "rocq-runtime.plugins.micromega"
  ...
  TACTIC EXTEND Lia
  | [ "xlia" tactic(t) ] -> { Coq_micromega.xlia (Tacinterp.tactic_of_value ist t) }
  END

In order to call the code between curly braces one has to run

  coq.ltac.call-mltac "rocq-runtime.plugins.micromega" "Lia" 0 G GL

Note that each TACTIC EXTEND block can have many entries and their numbering
starts from 0. Also, each block has a name, "Lia" in this case.

When the diagnostic is (error Msg), then GL is not set.

Supported attributes:
- @no-tc! (default false, do not infer typeclasses)|}))))))),
    (fun plugin block index { proof_context; evar; tac_args } _ diag ~depth _ _ -> abstract__grab_global_env_keep_sigma "coq.ltac.call-mltac" (fun state ->
      let no_tc = if proof_context.options.no_tc = Some true then true else false in
      let open Ltac_plugin in

       let tac_args = tac_args |> List.map (function
         | Rocq_elpi_arg_HOAS.Ctrm t -> Tacinterp.Value.of_constr t
         | Rocq_elpi_arg_HOAS.Cstr s -> Geninterp.(Val.inject (val_tag (Genarg.topwit Stdarg.wit_string))) s
         | Rocq_elpi_arg_HOAS.Cint i -> Tacinterp.Value.of_int i
         | Rocq_elpi_arg_HOAS.CLtac1 x -> Geninterp.(Val.inject (val_tag (Topwit Ltac_plugin.Tacarg.wit_tactic))) x) in
       let tactic =
         let tacname = Tacexpr.{ mltac_name  = { mltac_plugin  = plugin; mltac_tactic = block; }; mltac_index = index } in
         Tacenv.interp_ml_tactic tacname tac_args (Tacinterp.default_ist ()) in

      match call_tactic ~depth state ~no_tc proof_context evar tactic with
      | Result.Ok (state, subgoals, assignments) ->
        (* universe constraints fixed by the code above*)
        Univ.ContextSet.empty, state, !: subgoals +! B.mkOK, assignments
      | Result.Error ie ->
        match diag with
        | Data B.OK -> raise No_clause (* optimization: don't print the error if caller wants OK *)
        | _ ->
          let error = string_of_ppcmds proof_context.options @@ CErrors.iprint_no_report ie in
          Univ.ContextSet.empty, state, ?: None +! B.mkERROR error, []
      ))),
  DocAbove);

  MLCode(Pred("coq.ltac.call-simple-mltac",
    In(B.string, "PluginName",
    In(B.string, "BlockName",
    In(B.int, "BlockIndex",
    CIn(goal, "G",
    COut(B.listC goal,"GL",
    InOut(B.ioarg B.diagnostic, "Diagnostic",
    Full(raw_ctx, {|Like coq.ltac.call-mltac but Tac is not allowed to
generate new goals GL in different contexts. For example "intro" does not
obey this restriction.

Supported attributes:
- @no-tc! (default false, do not infer typeclasses)|}))))))),
    (fun plugin block index { proof_context; evar; tac_args } _ diag ~depth _ _ -> abstract__grab_global_env_keep_sigma "coq.ltac.call-mltac" (fun state ->
      let no_tc = if proof_context.options.no_tc = Some true then true else false in
      let open Ltac_plugin in

       let tac_args = tac_args |> List.map (function
         | Rocq_elpi_arg_HOAS.Ctrm t -> Tacinterp.Value.of_constr t
         | Rocq_elpi_arg_HOAS.Cstr s -> Geninterp.(Val.inject (val_tag (Genarg.topwit Stdarg.wit_string))) s
         | Rocq_elpi_arg_HOAS.Cint i -> Tacinterp.Value.of_int i
         | Rocq_elpi_arg_HOAS.CLtac1 x -> Geninterp.(Val.inject (val_tag (Topwit Ltac_plugin.Tacarg.wit_tactic))) x) in
       let tactic =
         let tacname = Tacexpr.{ mltac_name  = { mltac_plugin  = plugin; mltac_tactic = block; }; mltac_index = index } in
         Tacenv.interp_ml_tactic tacname tac_args (Tacinterp.default_ist ()) in

      match call_tactic ~depth state ~no_tc proof_context evar tactic with
      | Result.Ok (state, subgoals, assignments) ->
        let subgoals = List.map (fun evar -> {
            caller = Some (API.RawOpaqueData.of_string (Format.asprintf "%s#%s(%d)" plugin block index));
            proof_context; evar; tac_args = [] })
          subgoals in
        (* universe constraints fixed by the code above*)
        Univ.ContextSet.empty, state, !: subgoals +! B.mkOK, assignments
      | Result.Error ie ->
        match diag with
        | Data B.OK -> raise No_clause (* optimization: don't print the error if caller wants OK *)
        | _ ->
          let error = string_of_ppcmds proof_context.options @@ CErrors.iprint_no_report ie in
          Univ.ContextSet.empty, state, ?: None +! B.mkERROR error, []
      ))),
  DocAbove);


  MLCode(Pred("coq.ltac.call-ltac1",
    In(B.any, "Tac",
    CIn(goal, "G",
    Out(list sealed_goal,"GL",
    VariadicInOut(raw_ctx,B.ioargC (CConv.(!>) B.diagnostic), {|Calls Ltac1 tactic Tac on goal G (passing the arguments of G, see coq.ltac.call for a handy wrapper).
It accepts one diagnostic argument, defaults to ok if omitted.
Tac can either be a string (the tactic name), or a value
of type ltac1-tactic, see the tac argument constructor
and the ltac_tactic:(...) syntax to pass arguments to
an elpi tactic.
Caveat:
  if Tac is a tactic name, then the tactic must be defined using
  "Ltac name := body", it cannot be a builtin one. For example
  "Ltac myapply x := apply x." lets one call apply by running
  coq.ltac.call-ltac1 "myapply" G GL.

When the diagnostic is (error Msg), then GL is not set.

Supported attributes:
- @no-tc! (default false, do not infer typeclasses)|})))),
    (fun tac { proof_context; evar; tac_args } _ diags ~depth _ _ -> abstract__grab_global_env_keep_sigma "coq.ltac.call-ltac1" (fun state ->
      let no_tc = if proof_context.options.no_tc = Some true then true else false in

       let tac_args = tac_args |> List.map Rocq_elpi_arg_HOAS.ltac1_of_arg in
       let tactic = apply_ltac1 ~depth tac tac_args in

      match call_tactic ~depth state ~no_tc proof_context evar tactic with
      | Result.Ok (state, subgoals, assignments) ->
        (* universe constraints fixed by the code above*)
        let diags =
          match diags with
          | [] -> []
          | _ :: _ :: _ -> elpi_type_error "coq.ltac.call-ltac1: too many arguments"
          | _ -> [Some B.mkOK] in
        Univ.ContextSet.empty, state, !: subgoals +! diags, assignments
      | Result.Error ie ->
        match diags with
        | [] -> raise No_clause (* optimization: don't print the error if caller wants OK *)
        | _ :: _ :: _ -> elpi_type_error "coq.ltac.call-ltac1: too many arguments"
        | [Data B.OK] -> raise No_clause (* optimization: don't print the error if caller wants OK *)
        | _ ->
          let error = string_of_ppcmds proof_context.options @@ CErrors.iprint_no_report ie in
          Univ.ContextSet.empty, state, ?: None +! [Some(B.mkERROR error)], []
      ))),
  DocAbove);

  MLCode(Pred("coq.ltac.call-simple-ltac1",
    In(B.any, "Tac",
    CIn(goal, "G",
    COut(B.listC goal,"GL",
    InOut(B.ioarg B.diagnostic, "Diagnostic",
    Full(raw_ctx, {|Like coq.ltac.call-ltac1 but Tac is not allowed to
generate new goals GL in different contexts. For example "intro" does not
obey this restriction.

Supported attributes:
- @no-tc! (default false, do not infer typeclasses)|}))))),
    (fun tac { proof_context; evar; tac_args } _ diag ~depth _ _ -> abstract__grab_global_env_keep_sigma "coq.ltac.call-simple-ltac1" (fun state ->
      let no_tc = if proof_context.options.no_tc = Some true then true else false in

       let tac_args = tac_args |> List.map Rocq_elpi_arg_HOAS.ltac1_of_arg in
       let tactic = apply_ltac1 ~depth tac tac_args in

      match call_tactic ~depth state ~no_tc proof_context evar tactic with
      | Result.Ok (state, subgoals, assignments) ->
        let subgoals = List.map (fun evar -> {
            caller = Some tac; proof_context; evar; tac_args = [] })
          subgoals in
        (* universe constraints fixed by the code above*)
        Univ.ContextSet.empty, state, !: subgoals +! B.mkOK, assignments
      | Result.Error ie ->
        match diag with
        | Data B.OK -> raise No_clause (* optimization: don't print the error if caller wants OK *)
        | _ ->
          let error = string_of_ppcmds proof_context.options @@ CErrors.iprint_no_report ie in
          Univ.ContextSet.empty, state, ?: None +! B.mkERROR error, []
      ))),
  DocAbove);

  MLCode(Pred("coq.ltac.name-uvar",
    In(B.poly "term","E",
    In(id,"Name",
    Full(raw_ctx, {|gives Name to the evar E, as ?[Name] does in Rocq.
E must be a unification variable linked to a Rocq evar, as the ones
of goals. It fails if Name is used by another evar.
On Rocq 9.2 and later, names previously given to E (e.g. the ones
generated by Elpi) are not removed.|}))),
  (fun t name ~depth _ csts state ->
     match Rocq_elpi_HOAS.uvar2evar ~depth csts state t with
     | Some ev -> name_evar ~depth state ev name
     | None ->
         err Pp.(str "coq.ltac.name-uvar: not an evar: " ++
           str (pp2string (API.RawPp.term depth) t)))),
  DocAbove);

  LPCode {|
% [coq.ltac.name-goal G Name] gives Name to the goal G, see
% coq.ltac.name-uvar.
func coq.ltac.name-goal goal, id.
coq.ltac.name-goal (goal _ _ _ E _) N :- coq.ltac.name-uvar E N.

% [coq.ltac.name-sealed-goal G Name] gives Name to the goal G, see
% coq.ltac.name-uvar.
func coq.ltac.name-sealed-goal sealed-goal, id.
coq.ltac.name-sealed-goal (nabla G) N :- pi x\ coq.ltac.name-sealed-goal (G x) N.
coq.ltac.name-sealed-goal (seal G) N :- coq.ltac.name-goal G N.
|};

  MLCode(Pred("coq.ltac.goal-name-free?",
    In(id,"Name",
    Read(raw_ctx, {|fails if a goal (an evar) is called Name.|})),
  (fun name ~depth _ _ state ->
     if evar_of_name (get_sigma state) name = None then () else raise No_clause)),
  DocAbove);

  MLCode(Pred("coq.ltac.fresh-goal-name",
    In(id,"Name",
    Out(id,"FreshName",
    Read(raw_ctx, {|FreshName is a variant of Name.
No goal is called FreshName.|}))),
  (fun name _ ~depth _ _ state ->
     let sigma = get_sigma state in
     let taken id = evar_of_name sigma (Id.to_string id) <> None in
     !: (Id.to_string (Namegen.next_ident_away_from (Id.of_string name) taken)))),
  DocAbove);

  MLCode(Pred("coq.ltac.goal-name->sealed-goal",
    In(id,"Name",
    Out(sealed_goal,"G",
    Read(raw_ctx, {|finds the goal G called Name.
It fails if there is no such goal.|}))),
  (fun name _ ~depth _ _ state -> !: (undefined_evar_of_name (get_sigma state) name))),
  DocAbove);

  MLCode(Pred("coq.ltac.goal-name->goal",
    In(id,"Name",
    Out(B.poly "goal","G",
    Full(proof_context, {|finds the goal G called Name.
It fails if there is no such goal.
It is an error if the goal does not live in the current proof
context, see also coq.ltac.goal-name->sealed-goal.|}))),
  (fun name _ ~depth proof_context csts state ->
     let ev = undefined_evar_of_name (get_sigma state) name in
     match Rocq_elpi_HOAS.goal2lp ~depth csts state proof_context ev with
     | Result.Ok (state, g, gls) -> state, !: g, gls
     | Result.Error _ ->
         err Pp.(str "coq.ltac.goal-name->goal: the goal " ++ str name ++
           str " does not live in the current proof context")
     )),
  DocAbove);

  MLCode(Pred("coq.ltac.id-free?",
  In(id, "ID",
  CIn(goal, "G",
  Read(raw_ctx, {|fails if G has a hypothesis named ID.|}))),
  (fun id { proof_context } ~depth _ _ _ ->
     if not @@ Id.Set.mem (Names.Id.of_string_soft id) proof_context.names then ()
     else raise No_clause)),
  DocAbove);

  MLCode(Pred("coq.ltac.fresh-id",
  In(B.unspec id, "Default",
  CIn(B.unspecC term, "Ty",
  Out(id,"FreshID",
  Read(proof_context, {|generates a name.
FreshID is a variant of Default ("x" if not given) that is not
the name of a hypothesis of the current proof context.
If Ty is given and a name is reserved for Ty (see Implicit Types),
that name is used instead of Default.|})))),
  (fun id ty _ ~depth proof_context  _ state ->
     let id = match id with Unspec -> "x" | Given x -> x in
     let id =
       match ty with
       | Unspec -> Namegen.next_ident_away (Names.Id.of_string_soft id) proof_context.names
       | Given ty ->
         let env = proof_context.env in
         let sigma = get_sigma state in
         next_name_away_with_default_using_types env sigma id Name.Anonymous proof_context.names ty in
     !: (Id.to_string id))),
  DocAbove);

  LPDoc "-- Coq's options system --------------------------------------------";

  MLData goption;

  MLCode(Pred("coq.option.get",
    In(B.list B.string,"Option",
    Out(goption,"Value",
    Easy "reads Option. Reading a non existing option is a fatal error.")),
  (fun name _ ~depth ->
    let table = Goptions.get_tables () in
    match Goptions.OptionMap.find_opt name table with
    | Some { Goptions.opt_value = x; _ }  -> !: x
    | None -> err Pp.(str "option " ++ str (String.concat " " name) ++ str" does not exist"))),
  DocAbove);

  MLCode(Pred("coq.option.set",
    In(B.list B.string,"Option",
    In(goption,"Value",
    Easy "writes Option. Writing a non existing option is a fatal error.")),
  (fun name value ~depth -> goption_set name value)),
  DocAbove);

  MLCode(Pred("coq.option.available?",
    In(B.list B.string,"Option",
    Out(B.bool,"Deprecated",
    Easy "checks if Option exists and tells if is deprecated (tt) or not (ff)")),
  (fun name _ ~depth ->
      match is_available_option name with
      | None -> raise No_clause
      | Some e -> !: e)
    ),
  DocAbove);

  MLCode(Pred("coq.option.add",
    In(B.list B.string,"Option",
    In(goption,"Value",
    In(B.unspec B.bool,"Deprecated",
    Easy {|
adds a new option to Coq setting its current value (and type).
Deprecated can be left unspecified and defaults to ff.
This call cannot be undone in a Coq interactive session, use it once
and for all in a .v file which your clients will load. Eg.

  Elpi Query lp:{{ coq.option.add ... }}.

|}))),
  (fun key value depr ~depth ->
    let depr = Option.default false @@ unspec2opt depr in
    Lib.add_leaf @@ inGoption (depr,key,value))),
  DocAbove);

  LPDoc "-- Datatypes conversions --------------------------------------------";

  MLData name;

  MLCode(Pred("coq.name-suffix",
    In(name, "Name",
    In(B.any,  "Suffix",
    Out(name,"NameSuffix",
    Easy "suffixes a Name with a string or an int or another name"))),
  (fun n suffix _ ~depth ->
     match E.look ~depth suffix with
     | E.CData i when API.RawOpaqueData.(is_string i || is_int i || isname i) ->
         let s = Pp.string_of_ppcmds (Name.print @@ Context.binder_name n) in
         let suffix =
           if API.RawOpaqueData.is_string i then API.RawOpaqueData.to_string i
           else if API.RawOpaqueData.is_int i then string_of_int (API.RawOpaqueData.to_int i)
           else Pp.string_of_ppcmds (Name.print (Context.binder_name @@ nameout i)) in
         let s = s ^ suffix in
         !: (Context.map_annot (fun _ -> Name.mk_name (Id.of_string s)) n)
     | _ -> err Pp.(str "coq.name-suffix: suffix is not int, nor string nor name"))),
  DocAbove);

  MLCode(Pred("coq.string->name",
    In(B.string, "Hint",
    Out(name,  "Name",
    Full(global, "creates a name hint using a relevance variable"))),
  (fun s _ ~depth _ _ state -> 
    let state, s = mk_coq_name state (Id.of_string s) in
    state, !: s, [])),
  DocAbove);

  MLCode(Pred("coq.string->name-relevant",
    In(B.string, "Hint",
    Out(name,  "Name",
    Easy("creates a name hint with the relevant mark (see SProp)"))),
  (fun s _ ~depth ->
    let s = EConstr.nameR (Id.of_string s) in
    !: s)),
  DocAbove);

  MLCode(Pred("coq.string->name-irrelevant",
    In(B.string, "Hint",
    Out(name,  "Name",
    Easy("creates a name hint with the irrelevant mark (see SProp)"))),
  (fun s _ ~depth ->
    let s = Context.make_annot (Name.mk_name (Id.of_string s)) EConstr.ERelevance.irrelevant in
    !: s)),
  DocAbove);

  LPCode {|
func coq.id->name id -> name.
coq.id->name S N :- coq.string->name-relevant S N.
func coq.id->name-relevant id -> name.
coq.id->name-relevant S N :- coq.string->name-relevant S N.
func coq.id->name-irrelevant id -> name.
coq.id->name-irrelevant S N :- coq.string->name-irrelevant S N.
  |};

  MLCode(Pred("coq.name->id",
    In(name, "Name",
    Out(id,  "Id",
    Easy "tuns a pretty printing hint into a string. This API is for internal use, no guarantee on its behavior.")),
  (fun n _ ~depth ->
     match Context.binder_name n with
     | Name.Anonymous -> !: "_"
     | Name.Name s -> !: (Id.to_string s))),
  DocAbove);

  MLCode(Pred("coq.name.relevant?",
    In(name, "Name",
    Out(option bool,  "Relevance",
    Read(global, "Reads the relevance mark. none means unset, some tt means relevant."))),
  (fun n _ ~depth _ _ state ->
     let sigma = get_sigma state in
     match EConstr.ERelevance.kind sigma @@ Context.binder_relevance n with
     | Sorts.Irrelevant -> !: (Some false)
     | Sorts.Relevant -> !: (Some true)
     | Sorts.RelevanceVar _ -> !: None)),
  DocAbove);


  MLCode(Pred("coq.gref->id",
    In(gref, "GR",
    Out(id, "Id",
    Read (unit_ctx, "extracts the label (last component of a full kernel name)"))),
  (fun gr _ ~depth _ _ state ->
    !: (gr2id state gr))),
   DocAbove);

  MLCode(Pred("coq.gref->string",
    In(gref, "GR",
    Out(B.string, "FullPath",
    Read(unit_ctx, "extract the full kernel name"))),
  (fun gr _ ~depth h c state ->
    let path = gr2path gr in
    let id = gr2id state gr in
    !: (String.concat "." (path @ [id])))),
  DocAbove);

  MLCode(Pred("coq.gref->path",
    In(gref, "GR",
    Out(B.list B.string, "FullPath",
    Read(unit_ctx, "extract the full path (kernel name without final id), each component is a separate list item"))),
  (fun gr _ ~depth h c state -> !: (gr2path gr))),
  DocAbove);

  Rocq_elpi_builtins_synterp.modpath_to_path;
  Rocq_elpi_builtins_synterp.modtypath_to_path;
  Rocq_elpi_builtins_synterp.modpath_to_library;
  Rocq_elpi_builtins_synterp.modtypath_to_library;

  MLCode(Pred("coq.term->string",
    CIn(failsafe_term,"T",
    Out(B.string, "S",
    Full(proof_context, {|prints a term T to a string S using Coq's pretty printer
Supported attributes:
- @ppwidth! N (default 80, max line length)
- @ppall! (default: false, prints all details)
- @ppmost! (default: false, prints most details)
- @pplevel! (default: _, prints parentheses to reach that level, 200 = off)
- @holes! (default: false, prints evars as _)|}))),
  (fun t _ ~depth proof_context constraints state ->
     let sigma = get_sigma state in
     let s = string_of_ppcmds proof_context.options (pr_econstr_env proof_context.options proof_context.env sigma t) in
     state, !: s, [])),
  DocAbove);

  MLCode(Pred("coq.term->pp",
    CIn(failsafe_term,"T",
    Out(ppboxes, "B",
    Full(proof_context, {|prints a term T to a pp.t B using Coq's pretty printer"
Supported attributes:
- @ppall! (default: false, prints all details)
- @ppmost! (default: false, prints most details)
- @pplevel! (default: _, prints parentheses to reach that level, 200 = off)
- @holes! (default: false, prints evars as _)|}))),
  (fun t _ ~depth proof_context constraints state ->
     let sigma = get_sigma state in
     let s = Pp.repr @@ pr_econstr_env proof_context.options proof_context.env sigma t in
     state, !: s, [])),
  DocAbove);

  MLCode(Pred("coq.goal->pp",
    CIn(goal,"G",
    Out(ppboxes, "B",
    Full(raw_ctx, {|prints a goal G to a pp.t B using Coq's pretty printer"
Supported attributes:
- @ppall! (default: false, prints all details)
- @ppmost! (default: false, prints most details)
- @pplevel! (default: _, prints parentheses to reach that level, 200 = off)
- @holes! (default: false, prints evars as _)|}))),
  (fun { proof_context; evar } _ ~depth _ _ state ->
     let sigma = get_sigma state in
     let s = Pp.(repr @@ with_pp_options proof_context.options.pp (fun flags ->
        v 0 @@
        pr_named_context_of proof_context.options proof_context.env sigma ++ cut () ++
        str "======================" ++ cut () ++
        pr_econstr_env_flagged flags proof_context.env sigma
          Evd.(evar_concl @@ find_undefined sigma evar))) in
     state, !: s, [])),
  DocAbove);

  LPDoc "-- Register -----------------------------------------------";

  MLData scheme_kind;
  MLData register;

  MLCode(Pred("coq.register",
    In(gref,"GR",
    In(register,"R",
    Full(global,"Registers GR as R (See Register Inline, Register Scheme)"))),
    (fun gr r ~depth ctx _ state ->
      let local = hint_locality ctx.options in
      match r with
      | Inline ->
        begin match gr with
        | GlobRef.ConstRef c -> Global.register_inline c
        | _ -> elpi_type_error "Register Inline: expecting a constant."
        end;
        state, (), []
      | Rocqlib x ->
        register_ref local x gr;
        state, (), []
      | Scheme(ref,k) ->
        let k = string_of_scheme_kind k in
        declare_scheme_for local k ref gr;
        state, (), []
      )),
  DocAbove);

    MLCode(Pred("coq.scheme",
    In(scheme_kind, "Kind",
    In(gref, "GR",
    Out(option gref, "Scheme",
    Easy "looks up the scheme of the given kind for GR. Returns none if GR is not an inductive or no such scheme is registered."))),
  (fun k gr _ ~depth ->
    !: (lookup_scheme_opt (string_of_scheme_kind k) gr))),
  DocAbove);

  LPDoc "-- Extra Dependencies -----------------------------------------------";

  MLCode(Pred("coq.extra-dep",
    In(id, "Identifier",
    Out(option id, "FileName",
    Easy "Resolve the file name of an extra dependency. See also Coq's From xxx Extra Dependency yyy as zzz.")),
  (fun id _ ~depth ->
    !: (try Some (ComExtraDeps.query_extra_dep (Names.Id.of_string id))
        with Not_found -> None))),
  DocAbove);

  LPDoc "-- Access to Elpi's data --------------------------------------------";

   (* Self modification *)
  MLData Rocq_elpi_builtins_synterp.clause;
  MLData Rocq_elpi_builtins_synterp.grafting;
  MLData Rocq_elpi_builtins_synterp.scope;

  LPCode {|
% see coq.elpi.accumulate-clauses
:index (1)
func coq.elpi.accumulate scope, id, clause.
coq.elpi.accumulate S N C :- coq.elpi.accumulate-clauses S N [C].
|};

  MLCode(Pred("coq.elpi.accumulate-clauses",
    In(B.unspec Rocq_elpi_builtins_synterp.scope, "Scope",
    In(id, "DbName",
    In(B.list Rocq_elpi_builtins_synterp.clause, "Clauses",
    Full (global, {|
Declare that the given clauses have to be added to the given db (see Elpi Db).
Clauses usually belong to Coq modules: the Scope argument lets one
select which module:
- execution site (default) is the module in which the program is
  invoked, the clauses will be accumulated when the execution of the program ends
- current is the module currently being constructed (see
  begin/end-module), the clauses will be accumulated when the execution of the program ends
  or the start of another program (whichever comes first)
- library is the current file (the module that is named after the file),
  the clauses will be accumulated when the execution of the program ends
The clauses are visible as soon as the enclosing module is Imported.
A clause that mentions a section variable is automatically discarded
at the end of the section.
Clauses cannot be accumulated inside functors.
Supported attributes:
- @local! (default: false, discard at the end of section or module)
- @global! (default: false, always active, only if Scope is execution-site, discouraged)|} )))),
    (fun scope dbname clauses ~depth {options} _ state ->
      Rocq_elpi_builtins_synterp.accumulate_clauses
        ~clauses_for_later:clauses_for_later_interp
        ~accumulate_to_db:(get_accumulate_to_db_interp()) ~preprocess_clause
        ~scope ~dbname clauses ~depth ~options state)),
  DocAbove);

  MLData argument_mode;

  MLCode(Pred("coq.elpi.add-predicate",
    In(B.bool,"Functional",
    In(B.string,"Db",
    In(B.unspec B.string,"Indexing",
    In(B.string,"PredName",
    In(B.list (B.pair argument_mode B.string),"Spec",
    Full(global,{|Declares a new predicate PredName in the data base Db.
Functional selects between the pred and func keywords (func requires
all inputs to precede all outputs, and falls back to :functional pred
otherwise). Indexing can be left unspecified. Spec gathers a mode and a
type for each argument. CAVEAT: types and indexing are strings
instead of proper data types; beware parsing errors are fatal.
Supported attributes:
- @local! (default: false, discard at the end of section or module)
- @global! (default: false, always active|})))))),
    coq_elpi_add_predicate),
  DocAbove);

  MLCode(Pred("coq.elpi.predicate?",
    In(B.string,"PredName",
    Full(global,"Tells if a predicate called PredName exists")),
    (fun name ~depth _ _ state ->
      try
        Elpi.API.RawQuery.global_name_to_constant state name |> ignore;
        state, (), []
      with Elpi.API.Error.ElpiError _ | Not_found -> raise No_clause
      )),
  DocAbove);

  MLCode(Pred("coq.elpi.predicate",
    In(B.string,"PredName",
    In(list B.any,"Args",
    Out(B.poly "prop","Pred",
    Full(global,"Pred is the application of PredName to Args")))),
    (fun name args _ ~depth _ _ state ->
      try
        let c = Elpi.API.RawQuery.global_name_to_constant state name in
        match args with
        | [] -> state, !: (E.mkGlobal c), []
        | x :: xs -> state, !: (E.mkApp c x xs), []
      with Not_found -> elpi_type_error ("predicate name expected, got " ^ name)
      )),
  DocAbove);


  ] @ Rocq_elpi_builtins_synterp.SynterpAction.builtins_interp @ [

  LPDoc "-- Utils ------------------------------------------------------------";
  ] @
  gref_set_decl @
  B.ocaml_map ~name:"coq.gref.map" gref (module GRMap) @
  B.ocaml_set ~name:"coq.univ.set" univ (module UnivSet) @
  B.ocaml_map ~name:"coq.univ.map" univ (module UnivMap) @
  universe_level_set_decl @
  B.ocaml_map ~name:"coq.univ.variable.map" universe_level_variable (module UnivLevelMap) @
  [
  MLData ppbox;
  MLData ppboxes;
  MLCode(Pred("coq.pp->string",
    In(ppboxes, "B",
    Out(B.string, "S",
    Read(global, {|Prints a pp.t box expression B to a string S
Supported attributes:
- @ppwidth! N (default 80, max line length)|}))),
  (fun box _ ~depth ctx _ _ ->
     !: (string_of_ppcmds ctx.options (Pp.unrepr box))
     )),
  DocAbove)

  ]

;;
