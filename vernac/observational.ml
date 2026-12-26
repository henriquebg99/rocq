(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(* This file generates terms for: *)
(* Observational equalities between inductive types *)
(* Index casting for indexed inductive types *)
(* Rewrite rules for cast on inductives *)
(* Rewrite rules for match on index casting *)

open CErrors
open Util
open Names
open Declarations
open Inductiveops
open Context.Rel.Declaration

let debug = CDebug.create ~name:"observational" ()

(** * Observational primitives *)

(** The number of indices that we support is limited by the constants [ap_ty<n>] that the library
    provides: we need [ap_ty<n+1>] for [n] indices. *)
let max_indices = 4

let obs_ref s =
  let s = "core.obseq." ^ s in
  match Rocqlib.lib_ref_opt s with
  | Some r -> r
  | None ->
    user_err Pp.(str "The observational primitive " ++ str s ++ str " is not registered." ++ spc () ++
                 str "Did you forget to load the library Corelib.Observational.Observational?")

let obs_const s = match obs_ref s with
  | GlobRef.ConstRef c -> c
  | _ -> user_err Pp.(str "core.obseq." ++ str s ++ str " should be registered to a constant.")

let mk_instance levels = EConstr.EInstance.make (UVars.Instance.of_array ([||], levels))

let mk_const name levels args = EConstr.mkApp (EConstr.mkConstU (name, mk_instance levels), args)

let obs_app s levels args = mk_const (obs_const s) levels args

let mk_type u = EConstr.mkType (Univ.Universe.make u)

(** @obseq@{u} ty tm1 tm2 *)
let make_obseq u ty tm1 tm2 =
  EConstr.mkApp (EConstr.mkRef (obs_ref "type", mk_instance [|u|]), [| ty; tm1; tm2 |])

(** @obseq@{v} Type@{u} ty1 ty2, or @obseq@{v} SProp ty1 ty2 *)
let make_obseqU ?(is_sprop=false) (u, v) ty1 ty2 =
  make_obseq v (if is_sprop then EConstr.mkSProp else mk_type u) ty1 ty2

(** @obseq_refl@{u} ty tm *)
let make_obseq_refl u ty tm =
  EConstr.mkApp (EConstr.mkRef (obs_ref "refl", mk_instance [|u|]), [| ty; tm |])

let make_symU (u, v) ty1 ty2 eq = obs_app "sym" [|v|] [| mk_type u; ty1; ty2; eq |]

let make_cast ?(is_sprop=false) (u, v) ty1 ty2 eq tm =
  if is_sprop then obs_app "cast_prop" [|v|] [| ty1; ty2; eq; tm |]
  else obs_app "cast" [|u; v|] [| ty1; ty2; eq; tm |]

let make_cast_refl (u, v) ty eq tm = obs_app "cast_refl" [|u; v|] [| ty; eq; tm |]

(** The levels at which the rules for [match] do their casts. The universe of the return type of
    a [match] cannot be bound by a rewrite rule, hence the library fixes them. *)
let case_univs () =
  let c = obs_const "case_cast" in
  let fail () = user_err Pp.(str "core.obseq.case_cast should be registered to an instance of cast.") in
  match (Global.lookup_constant c).const_body with
  | Def c ->
    begin match Constr.kind c with
      | Const (_, u) ->
        begin match UVars.Instance.to_array u with
          | [||], [|u; v|] -> (u, v)
          | _ -> fail ()
        end
      | _ -> fail ()
    end
  | Undef _ | OpaqueDef _ | Primitive _ | Symbol _ -> fail ()

(** * Contexts and renamings *)

module RelDecl = Context.Rel.Declaration

(** Weaken a renaming
   if `sigma : Delta -> Gamma` and Delta_0 has size n
   then `wkn n sigma : Delta ; Delta_0 -> Gamma` *)
let wkn n sigma = Esubst.el_shft n (Esubst.el_liftn n sigma)

let ren = EConstr.Vars.exliftn

let lift = EConstr.Vars.lift

let rel_list n ctx = Context.Rel.instance_list EConstr.mkRel n ctx

let mk_annot s = Context.make_annot (Name (Id.of_string s)) EConstr.ERelevance.irrelevant

(** Duplicate all the entries in a context, and return a substitution from the duplicated context.
    [subst2] is applied to the second copies, which are the innermost ones. *)
let duplicate_context subst2 ctx =
  let aux decl (r, nctx) =
    let decl = RelDecl.map_constr (ren r) decl in
    (Esubst.el_shft 1 (Esubst.el_liftn 2 r), RelDecl.map_constr subst2 decl :: decl :: nctx)
  in
  Context.Rel.fold_outside aux ctx ~init:(Esubst.el_id, Context.Rel.empty)

(** Instantiate a context with new evars, whose instance is returned from the innermost one.
    They are the pattern variables of a rewrite rule, except those for which [ignored] holds:
    these ones are inferred when typing the pattern, which leaves them out. *)
let evar_ctxt ~ignored env sigma ctx =
  let aux decl (sigma, ids, subst, i) = match decl with
    | LocalAssum (na, ty) ->
      let ty = EConstr.Vars.substl subst ty in
      let relevance = na.Context.binder_relevance in
      if ignored i then
        let src = Loc.tag Evar_kinds.InternalHole in
        let sigma, ev = Evarutil.new_evar ~src ~relevance env sigma ty in
        sigma, ids, ev :: subst, i - 1
      else
        let id = Namegen.next_name_away na.Context.binder_name ids in
        let src = Loc.tag (Evar_kinds.RewriteRulePattern (Name id)) in
        let sigma, ev = Evarutil.new_evar ~src ~relevance ~rrpat:true env sigma ty in
        sigma, Id.Set.add id ids, ev :: subst, i - 1
    | LocalDef (_, tm, _) -> sigma, ids, EConstr.Vars.substl subst tm :: subst, i - 1
  in
  let sigma, _, subst, _ =
    Context.Rel.fold_outside aux ctx ~init:(sigma, Id.Set.empty, [], List.length ctx)
  in
  sigma, subst

(** A pattern variable under the binders of [ctxt] *)
let evar_in_context env sigma name ctxt ty =
  let env = EConstr.push_rel_context ctxt env in
  let src = Loc.tag (Evar_kinds.RewriteRulePattern (Name (Id.of_string name))) in
  Evarutil.new_evar ~src ~relevance:EConstr.ERelevance.relevant ~rrpat:true env sigma ty

(** If gamma is an instance of the context Gamma,
    then this function produces the list of types of gamma *)
let types_of_instance ctx inst =
  let rec aux ctx inst = match ctx, inst with
    | LocalDef (_, tm, _) :: hyps, _ ->
      let subst, tys = aux hyps inst in
      EConstr.Vars.substl subst tm :: subst, tys
    | LocalAssum (_, ty) :: hyps, tm :: tl ->
      let subst, tys = aux hyps tl in
      tm :: subst, EConstr.Vars.substl subst ty :: tys
    | [], [] -> [], []
    | _ -> invalid_arg "types_of_instance"
  in
  List.rev (snd (aux ctx (List.rev inst)))

(** * Universes *)

let prop_error () =
  user_err Pp.(strbrk "Prop is not compatible with the observational mode. Use SProp instead." ++ spc () ++
               strbrk "(Hint: if your inductive definition is a sub-singleton, Rocq might put it in Prop without telling you)")

(** The single level of a sort, if any *)
let level_of_sort sigma s = match EConstr.ESorts.kind sigma s with
  | Sorts.Set -> Some Univ.Level.set
  | Sorts.Type u ->
    begin match List.filter (fun (l, n) -> not (Univ.Level.is_set l && Int.equal n 0)) (Univ.Universe.repr u) with
      | [] -> Some Univ.Level.set
      | [l, 0] -> Some l
      | _ -> None
    end
  | Sorts.Prop -> prop_error ()
  | Sorts.SProp | Sorts.GSort _ | Sorts.VSort _ -> None

let subst_levels src dst =
  let subst = Array.fold_left2 (fun acc l l' -> Univ.Level.Map.add l l' acc) Univ.Level.Map.empty src dst in
  EConstr.Vars.subst_univs_level_constr (Sorts.QVar.Map.empty, subst)

let new_level ?(rigid=Evd.univ_rigid) sigma = Evd.new_univ_level_variable rigid sigma

let new_levels ?rigid sigma n =
  let sigma, l = List.fold_left_map (fun sigma () -> new_level ?rigid sigma) sigma (List.make n ()) in
  sigma, Array.of_list l

let lt_level sigma u v = Evd.add_univ_constraints sigma (Univ.UnivConstraints.singleton (u, Univ.UnivConstraint.Lt, v))

let univ_decl levels = {
  UState.default_univ_decl with
  univdecl_extensible_qualities = false;
  univdecl_instance = Array.to_list levels;
  univdecl_extensible_instance = false;
}

let poly_flags = PolyFlags.make ~univ_poly:true ~cumulative:false ~collapse_sort_variables:true

(** The universe levels found in the instances of an inductive type *)
type kind =
| Mono
| Poly of UVars.AbstractContext.t
| Template of Univ.Level.t array
  (** The levels stand for the ones of the parameters, they do not appear in the terms *)

let is_template = function Template _ -> true | Mono | Poly _ -> false

(** Universe of an index *)
type index_level =
| Fixed of Univ.Level.t (** Set or a global level *)
| Instance of int       (** a level of the inductive type *)
| Above                 (** the sort is not a level, we take another one above it *)

(** * Description of an inductive type *)

type ind_info = {
  ind : inductive;
  kind : kind;
  consnames : Id.t array;
  index_levels : index_level list;
  extra_levels : int; (** number of additional levels of the forded constructors *)
  global_levels : Univ.Level.t array; (** those levels, for a monomorphic inductive type *)
}

(** An inductive type for a given universe instance *)
type ind_inst = {
  params : EConstr.rel_context;
  indices : EConstr.rel_context;    (** defined in context `params` *)
  family : inductive_family;        (** defined in context `params` *)
  applied : EConstr.t;              (** defined in context `params ; indices` *)
  constructors : constructor_summary array;     (** defined in context `params ; indices` *)
}

(** Casting between two instances of such a type is the identity *)
let is_closed_type info =
  let mib = Global.lookup_mind (fst info.ind) in
  List.is_empty mib.mind_params_ctxt && List.is_empty info.index_levels &&
  match info.kind with Mono -> true | Poly auctx -> UVars.AbstractContext.is_empty auctx | Template _ -> false

let n_levels = function
  | Mono -> 0
  | Poly auctx -> snd (UVars.AbstractContext.size auctx)
  | Template defaults -> Array.length defaults

(** Fresh levels for an inductive type, with their constraints *)
let fresh_ind_levels sigma kind =
  let sigma, levels = new_levels sigma (n_levels kind) in
  let sigma = match kind with
    | Poly auctx ->
      let inst = UVars.Instance.of_array ([||], levels) in
      Evd.add_poly_constraints sigma (UVars.AbstractContext.instantiate inst auctx)
    | Mono | Template _ -> sigma
  in
  sigma, levels

let instantiate_ind env ind kind levels =
  let mib = Environ.lookup_mind (fst ind) env in
  let inst, subst = match kind with
    | Poly _ -> UVars.Instance.of_array ([||], levels), (fun c -> c)
    | Mono -> UVars.Instance.empty, (fun c -> c)
    | Template defaults -> UVars.Instance.empty, subst_levels defaults levels
  in
  let subst_ctxt ctxt = List.map (RelDecl.map_constr subst) ctxt in
  let params = subst_ctxt (EConstr.of_rel_context (Inductive.inductive_paramdecls (mib, inst))) in
  let uinst = EConstr.EInstance.make inst in
  let family = make_ind_family ((ind, uinst), rel_list 0 params) in
  let indices = subst_ctxt (get_arity env family) in
  let full_family = lift_inductive_family (List.length indices) family in
  let applied = mkAppliedInd (make_ind_type (full_family, rel_list 0 indices)) in
  let constructors = get_constructors env full_family in
  let constructors = Array.map (fun cs ->
      { cs with cs_args = subst_ctxt cs.cs_args; cs_concl_realargs = Array.map subst cs.cs_concl_realargs })
      constructors
  in
  { params; indices; family; applied; constructors }

(** The levels of the indices, given the ones of the inductive type and the additional ones *)
let get_index_levels info levels extras =
  List.map (function Fixed l -> l | Instance i -> levels.(i) | Above -> extras.(0)) info.index_levels

(** The level above those of the indices, needed to compare two indices of different types *)
let get_next_level info extras =
  if List.length info.index_levels < 2 then None else Some (Array.last extras)

let sorts_of_context env sigma ctxt telescope =
  let aux decl (ctxt, sorts) =
    let env = EConstr.push_rel_context ctxt env in
    decl :: ctxt, Retyping.get_sort_of env sigma (RelDecl.get_type decl) :: sorts
  in
  List.rev (snd (Context.Rel.fold_outside aux telescope ~init:(ctxt, [])))

(** * Equalities of telescopes *)

(** This function uses the constant ap_ty to obtain an equality between two instances of the last
   type of a (smashed) context
   - telescope should be a smashed context of n+1 types
   - univs are the levels for the types in telescope, starting from the outermost one, each one but
     the first being paired with a greater level
   - inst0 and inst1 are two instances of size n of the first n types of context
   - eqs is a list of n equalities between inst0 and inst1
   Instances and equalities start from the outermost one. *)
let make_ap_ty telescope (u0, univs) inst0 inst1 eqs =
  let n = List.length eqs in
  assert (Int.equal (List.length telescope) (n + 1) && Int.equal (List.length univs) n);
  let _, tys = Context.Rel.fold_outside
      (fun decl (ctxt, tys) ->
         decl :: ctxt, EConstr.it_mkLambda_or_LetIn (RelDecl.get_type decl) ctxt :: tys)
      telescope ~init:([], [])
  in
  let args = List.flatten (List.map3 (fun x y e -> [x; y; e]) inst0 inst1 eqs) in
  let levels = u0 :: List.flatten (List.map (fun (u, v) -> [u; v]) univs) in
  obs_app ("ap_ty" ^ string_of_int n) (Array.of_list levels) (Array.of_list (List.rev tys @ args))

(** This function produces a context of equalities that encodes the equality of two instances
    - telescope should be a context of types (not necessarily smashed)
    - univs are the levels of the types, and next is a greater level (if there are several types)
    - inst0 and inst1 are two instances of the telescope *)
let telescope_equality telescope univs next inst0 inst1 =
  let telescope = List.rev (EConstr.Vars.smash_rel_context telescope) in
  let rec aux k ctxt tys us xs ys telescope univs inst0 inst1 =
    (* ctxt has size k, tys us xs ys start from the innermost one and live under ctxt *)
    match telescope, univs, inst0, inst1 with
    | [], [], [], [] -> ctxt
    | ty :: telescope, u :: univs, x :: inst0, y :: inst1 ->
      let n = List.length tys in
      let ty = RelDecl.map_constr (EConstr.Vars.liftn k (n + 1)) ty in
      let x = lift k x and y = lift k y in
      let eq =
        if Int.equal n 0 then make_obseq u (RelDecl.get_type ty) x y
        else
          let v = Option.get next in
          let ty_x = EConstr.Vars.substl xs (RelDecl.get_type ty) in
          let ty_y = EConstr.Vars.substl ys (RelDecl.get_type ty) in
          let levels = match List.rev (u :: us) with
            | u0 :: us -> u0, List.map (fun u -> u, v) us
            | [] -> assert false
          in
          let eq_ty = make_ap_ty (ty :: tys) levels (List.rev xs) (List.rev ys) (rel_list 0 ctxt) in
          make_obseq u ty_y (make_cast (u, v) ty_x ty_y eq_ty x) y
      in
      aux (k + 1) (LocalAssum (mk_annot "e", eq) :: ctxt)
        (EConstr.Vars.lift_rel_context 1 (ty :: tys)) (u :: us)
        (List.map (lift 1) (x :: xs)) (List.map (lift 1) (y :: ys))
        telescope univs inst0 inst1
    | _ -> invalid_arg "telescope_equality"
  in
  aux 0 [] [] [] [] [] telescope univs inst0 inst1

(** * Declarations *)

let print_constr env sigma c = Termops.Internal.print_constr_env env sigma c

let declare_constant ?loc ~kind ~name entry =
  let c = Declare.declare_constant ?loc ~name ~kind entry in
  let () = Declare.assumption_message name in
  c

(** Typecheck a closed type, and declare it as an axiom or as a symbol which is polymorphic
    over [levels]. The symbols are the forded constructors, hence they unfold fixpoints. *)
let declare_poly ?loc ~symbol sigma levels name ty =
  let env = Global.env () in
  let () = debug Pp.(fun () -> str "Declaring" ++ spc () ++ Id.print name ++ str " :" ++ spc () ++
                               print_constr env sigma ty) in
  let sigma, _ = Typing.sort_of env sigma ty in
  let univs =
    if Array.is_empty levels then
      UState.Monomorphic_entry (Univ.ContextSet.empty, Univ.Level.Map.empty), UnivNames.empty_binders
    else Evd.check_univ_decl ~poly:poly_flags sigma (univ_decl levels)
  in
  let ty = EConstr.to_constr sigma ty in
  if symbol then
    declare_constant ?loc ~kind:Decls.IsSymbol ~name
      (Declare.SymbolEntry (Declare.symbol_entry ~univs ~unfold_fix:true ty))
  else
    declare_constant ?loc ~kind:Decls.(IsAssumption Logical) ~name
      (Declare.ParameterEntry (Declare.parameter_entry ~univs ty))

(** Declare the rule [lhs => rhs], where the pattern variables are evars and [levels] are the
    universe levels that the rule binds. The rule only applies if the [equalities] hold; [rhs_ty] is the
    type of [rhs], which is the one of [lhs] by default. *)
let declare_rewrite_rule ?loc ?rhs_ty ?(equalities=[]) sigma levels name lhs rhs =
  let env = Global.env () in
  let () = debug Pp.(fun () -> str "Declaring the rewrite rule" ++ spc () ++ Id.print name ++ str " :" ++
                               spc () ++ print_constr env sigma lhs ++ spc () ++ str "=>" ++ spc () ++
                               print_constr env sigma rhs) in
  let sigma, ty = Typing.type_of env sigma lhs in
  let ty = Option.default ty rhs_ty in
  let make_rhs sigma =
    let sigma = Typing.check env sigma rhs ty in
    sigma, rhs
  in
  (* The levels that a pattern cannot bind are replaced by other ones, so that the constraints of
     the replacement term do not always follow from the ones of the pattern. *)
  let missing_constraints pp =
    debug Pp.(fun () -> str "The rewrite rule" ++ spc () ++ Id.print name ++ spc () ++
                        str "needs the constraints" ++ spc () ++ pp)
  in
  let rule =
    ComRewriteRule.make_rule ?lhs_loc:loc ?rhs_loc:loc ~missing_constraints ~equalities ~poly:poly_flags
      env sigma (univ_decl levels |> fun d -> { d with UState.univdecl_extensible_instance = true })
      lhs make_rhs
  in
  Global.add_rewrite_rules name { rewrules_rules = [rule] }

(** * Constructors *)

type constructor_info = {
  args : EConstr.rel_context;   (** defined in context `params ; indices` *)
  constr : Univ.Level.t array -> Univ.Level.t array -> EConstr.t;
  (** defined in context `params ; indices ; args`, for some levels of the inductive type and some
      additional levels *)
  name : Id.t;
  base_name : Id.t; (** the name of the normal constructor, even for a forded one *)
}

let add_prefix prefix id suffix = Id.of_string (prefix ^ Id.to_string id ^ suffix)

let normal_constructor info inst i =
  let cs = inst.constructors.(i) in
  let constr levels _ =
    let c = build_dependent_constructor cs in
    match info.kind with
    | Mono | Template _ -> c
    | Poly _ ->
      let _, args = EConstr.decompose_app Evd.empty c in
      EConstr.mkApp (EConstr.mkConstructU (fst cs.cs_cstr, mk_instance levels), args)
  in
  { args = cs.cs_args; constr; name = info.consnames.(i); base_name = info.consnames.(i) }

(** The forded version of a constructor c : forall args, I params t is

      c_cast : forall indices args, indices ~ t -> I params indices *)

let forded_name info i = add_prefix "" info.consnames.(i) "_cast"

let forded_args info inst levels extras i =
  let cs = inst.constructors.(i) in
  let n_args = List.length cs.cs_args in
  let n_indices = List.length inst.indices in
  let telescope = EConstr.Vars.lift_rel_context (n_args + n_indices) inst.indices in
  telescope_equality telescope (get_index_levels info levels extras) (get_next_level info extras)
    (rel_list n_args inst.indices) (Array.to_list cs.cs_concl_realargs)
  @ cs.cs_args

let forded_constructor info inst levels extras i cst =
  let args = forded_args info inst levels extras i in
  let ctxt = args @ inst.indices @ inst.params in
  let constr levels extras =
    let levels = if Array.is_empty info.global_levels then Array.append levels extras else [||] in
    mk_const cst levels (Context.Rel.instance EConstr.mkRel 0 ctxt)
  in
  { args; constr; name = forded_name info i; base_name = info.consnames.(i) }

(** Additional levels for the forded constructors, with their constraints *)
let fresh_extra_levels env sigma info inst levels =
  if not (Array.is_empty info.global_levels) then sigma, info.global_levels
  else
    let sigma, extras = new_levels sigma info.extra_levels in
    let sorts = sorts_of_context env sigma inst.params (EConstr.Vars.smash_rel_context inst.indices) in
    let index_levels = get_index_levels info levels extras in
    let sigma = List.fold_left2 (fun sigma s l ->
        Evd.set_leq_sort sigma s (EConstr.ESorts.make (Sorts.sort_of_univ (Univ.Universe.make l))))
        sigma sorts index_levels
    in
    let sigma = match get_next_level info extras with
      | None -> sigma
      | Some n -> List.fold_left (fun sigma l -> lt_level sigma l n) sigma index_levels
    in
    sigma, extras

let declare_forded_constructor ?loc info i =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let sigma, levels = fresh_ind_levels sigma info.kind in
  let inst = instantiate_ind env info.ind info.kind levels in
  let sigma, extras = fresh_extra_levels env sigma info inst levels in
  let args = forded_args info inst levels extras i in
  let ty = EConstr.it_mkProd_or_LetIn (lift (List.length args) inst.applied)
      (args @ inst.indices @ inst.params)
  in
  let levels = if Array.is_empty info.global_levels then Array.append levels extras else [||] in
  declare_poly ?loc ~symbol:true sigma levels (forded_name info i) ty

(** Reflexivity for all the forded arguments, in context `params ; indices ; args`. Its types are
    those of the forded arguments when the indices are the ones of the constructor. *)
let forded_reflexive_instance info inst levels extras i =
  let cs = inst.constructors.(i) in
  let wk = List.length cs.cs_args + List.length inst.indices in
  let indices = EConstr.Vars.smash_rel_context (EConstr.Vars.lift_rel_context wk inst.indices) in
  let expected = Array.to_list cs.cs_concl_realargs in
  let tys = types_of_instance indices expected in
  let next = get_next_level info extras in
  List.map3 (fun k (u, ty) tm ->
      if Int.equal k 0 then make_obseq_refl u ty tm
      else
        let v = Option.get next in
        make_cast_refl (u, v) ty (make_obseq_refl v (mk_type u) ty) tm)
    (List.init (List.length tys) (fun k -> k))
    (List.combine (get_index_levels info levels extras) tys)
    expected

(** * Observational equalities, and casts of the arguments *)

(** All the levels for two instances of an inductive type *)
type double_levels = {
  side1 : Univ.Level.t array;
  side2 : Univ.Level.t array;
  extras : Univ.Level.t array;
  univ : Univ.Level.t * Univ.Level.t; (** level of the equality between the instances, and next one *)
}

let instance_of_double_levels info l =
  let sides = if is_template info.kind then [||] else Array.append l.side1 l.side2 in
  let extras = if Array.is_empty info.global_levels then l.extras else [||] in
  Array.concat [sides; extras; [| fst l.univ; snd l.univ |]]

(** The levels to declare the axioms. For template polymorphic inductive types, there is no
    instance hence we only have the level of the equality. With [one_side], there is only one
    instance of the inductive type. *)
let fresh_double_levels ?(one_side=false) env sigma info =
  let sigma, u = new_level sigma in
  let sigma, v = new_level sigma in
  let sigma = lt_level sigma u v in
  let sigma, side1, side2 =
    if is_template info.kind then
      let l = Array.make (n_levels info.kind) u in
      sigma, l, l
    else
      let sigma, side1 = fresh_ind_levels sigma info.kind in
      let sigma, side2 = if one_side then sigma, [||] else fresh_ind_levels sigma info.kind in
      sigma, side1, side2
  in
  let inst = instantiate_ind env info.ind info.kind side1 in
  sigma, inst, { side1; side2; extras = [||]; univ = (u, v) }

type double_context = {
  hyps : EConstr.rel_context;
  (** two instances of the parameters and indices + the equality between the inductive types *)
  args1 : EConstr.rel_context;
  (** the arguments of the constructor for the first instance, defined in `hyps` *)
  args2 : EConstr.rel_context;
  (** local definitions for the casted arguments, defined in `hyps ; args1` *)
  ren1 : EConstr.t -> int -> EConstr.t;
  ren2 : EConstr.t -> int -> EConstr.t;
  (** from `params ; indices ; ctx` to `hyps ; ctx`, with the length of ctx *)
}

(** Cast the arguments of a constructor from an instance of the inductive type to another one.
    [axiom] is called for each argument, with a context and an equality in this context that must
    be deduced from it. *)
let cast_arguments env sigma inst levels args ~axiom =
  let subst2 =
    if Array.equal Univ.Level.equal levels.side1 levels.side2 then fun c -> c
    else subst_levels levels.side1 levels.side2
  in
  let r, dup = duplicate_context subst2 (inst.indices @ inst.params) in
  let ty1 = ren r inst.applied in
  let ty2 = subst2 (ren (Esubst.el_liftn 1 r) inst.applied) in
  let hyps = LocalAssum (mk_annot "e", make_obseqU levels.univ ty1 ty2) :: dup in
  let r1 = Esubst.el_shft 1 (Esubst.el_liftn 1 r) in
  let r2 = Esubst.el_shft 1 (Esubst.el_liftn 2 r) in
  let ren1 c n = ren (Esubst.el_liftn n r1) c in
  let ren2 c n = subst2 (ren (Esubst.el_liftn n r2) c) in
  (* `params ; indices ; args` to `hyps ; args1 ; wk` *)
  let to_1 wk n c = ren (wkn wk (Esubst.el_liftn n r1)) c in
  (* `params ; indices ; args` to `hyps ; args1 ; args2` *)
  let to_2 n_args1 n c = subst2 (ren (Esubst.el_liftn n (wkn n_args1 r2)) c) in
  let aux decl (args1, args2, cnt) =
    let n = List.length args1 in
    match decl with
    | LocalAssum (na, ty) ->
      let ctxt = args2 @ args1 @ hyps in
      let ty1 = to_1 n n ty and ty2 = to_2 n n ty in
      let sort = Retyping.get_sort_of (EConstr.push_rel_context ctxt env) sigma ty1 in
      let is_sprop = EConstr.ESorts.is_sprop sigma sort in
      let eq = axiom cnt ctxt (make_obseqU ~is_sprop levels.univ ty1 ty2) in
      (* we add an argument, then its cast *)
      let args1 = LocalAssum (na, to_1 0 n ty) :: args1 in
      let wk = ren (Esubst.el_liftn n (Esubst.el_shft 1 Esubst.el_id)) in
      let args2 = EConstr.Vars.lift_rel_context 1 args2 in
      let tm = make_cast ~is_sprop levels.univ (wk ty1) (wk ty2) (wk eq) (EConstr.mkRel (n + 1)) in
      (args1, LocalDef (na, tm, wk ty2) :: args2, cnt + 1)
    | LocalDef _ ->
      let args1 = RelDecl.map_constr (to_1 0 n) decl :: args1 in
      let args2 = EConstr.Vars.lift_rel_context 1 args2 in
      let args2 = RelDecl.map_constr (to_2 (n + 1) n) decl :: args2 in
      (args1, args2, cnt)
  in
  let args1, args2, _ = Context.Rel.fold_outside aux args ~init:([], [], 0) in
  { hyps; args1; args2; ren1; ren2 }

let obs_eq_name c cnt = add_prefix "obseq_" c.base_name ("_" ^ string_of_int cnt)

(** Declare the observational equality axioms for the arguments of a constructor, and return them *)
let declare_obs_eqs ?loc env sigma info inst levels c =
  let axioms = ref [] in
  let axiom cnt ctxt ty =
    let ulevels = instance_of_double_levels info levels in
    let cst = declare_poly ?loc ~symbol:false sigma ulevels (obs_eq_name c cnt)
        (EConstr.it_mkProd_or_LetIn ty ctxt)
    in
    let () = axioms := cst :: !axioms in
    mk_const cst ulevels (Context.Rel.instance EConstr.mkRel 0 ctxt)
  in
  let _ : double_context = cast_arguments env sigma inst levels c.args ~axiom in
  Array.rev_of_list !axioms

let use_obs_eqs info levels axioms cnt ctxt _ =
  mk_const axioms.(cnt) (instance_of_double_levels info levels) (Context.Rel.instance EConstr.mkRel 0 ctxt)

(** * Rewrite rules *)

(** The levels of the constructor in the left-hand sides. With cumulativity they can be different from
    those of its type in the cast, which are the ones that the equality uses, hence the rules bind
    the latter and ignore the former. A template polymorphic inductive type does not bind its levels,
    and those of its forded constructor must be the level of the cast, which is already bound. *)
let constructor_levels sigma info levels = match info.kind with
  | Poly _ | Template _ -> new_levels ~rigid:Evd.univ_flexible sigma (n_levels info.kind)
  | Mono -> sigma, levels.side1

(** The arguments of the type of the constructor are left out in the left-hand sides, since the
    constructor already binds its parameters and patterns are linear. *)
let make_lhs_cast env sigma info levels ty2 eq c1 =
  let inst = instantiate_ind env info.ind info.kind levels.side1 in
  let ctxt = inst.indices @ inst.params in
  let sigma, holes = evar_ctxt ~ignored:(fun _ -> true) env sigma ctxt in
  sigma, make_cast levels.univ (EConstr.Vars.substl holes inst.applied) ty2 eq c1

(** cast (I _ _) (I p2 x2) e (c p1 x1 args) => c p2 x2 (cast args) *)
let declare_cast_rule ?loc info axioms c =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let sigma, inst, levels = fresh_double_levels env sigma info in
  let sigma, extras = match info.index_levels with
    | [] -> sigma, [||]
    | _ -> fresh_extra_levels env sigma info inst levels.side1
  in
  let levels = { levels with extras } in
  let c = c inst levels.side1 extras in
  let axiom = use_obs_eqs info levels axioms in
  let ctx = cast_arguments env sigma inst levels c.args ~axiom in
  let n = List.length ctx.args1 in
  let ctxt = ctx.args1 @ ctx.hyps in
  let sigma, levels1 = constructor_levels sigma info levels in
  let c1 = ctx.ren1 (c.constr levels1 extras) n in
  (* from `hyps ; args` to `hyps ; args1 ; args2` *)
  let c2 = EConstr.Vars.liftn n (n + 1) (ctx.ren2 (c.constr levels.side1 extras) n) in
  let ty2 = lift n (ctx.ren2 inst.applied 0) in
  let sigma, lhs = make_lhs_cast env sigma info levels ty2 (EConstr.mkRel (n + 1)) c1 in
  let rhs = EConstr.it_mkLambda_or_LetIn c2 ctx.args2 in
  let sigma, subst = evar_ctxt ~ignored:(fun _ -> false) env sigma ctxt in
  let bound = instance_of_double_levels info levels in
  declare_rewrite_rule ?loc sigma bound (add_prefix "rewrite_" c.name "")
    (EConstr.Vars.substl subst lhs) (EConstr.Vars.substl subst rhs)

(** cast (I _ _) (I p2 x2) e (c p1 args) => c_cast p2 x2 (cast args) (cast refl)
    where the parameters of the equality axioms are p1 and the indices of c. *)
let declare_normal_to_forded ?loc info i axioms cst =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let sigma, inst, levels = fresh_double_levels env sigma info in
  (* There is no forded constructor in the pattern to bind the additional levels *)
  let extras =
    if not (Array.is_empty info.global_levels) then info.global_levels
    else
      let u, v = levels.univ in
      let n = info.extra_levels in
      let has_next = List.length info.index_levels >= 2 in
      Array.init n (fun k -> if has_next && Int.equal k (n - 1) then v else u)
  in
  let levels = { levels with extras } in
  let normal = normal_constructor info inst i in
  let forded = forded_constructor info inst levels.side1 extras i cst in
  let ctx = cast_arguments env sigma inst levels forded.args ~axiom:(use_obs_eqs info levels axioms) in
  let n = List.length ctx.args1 in
  let n_normal = List.length normal.args in
  let forded_args1, normal_args1 = List.chop (n - n_normal) ctx.args1 in
  let ctxt = normal_args1 @ ctx.hyps in
  let sigma, levels1 = constructor_levels sigma info levels in
  let c1 = ctx.ren1 (normal.constr levels1 extras) n_normal in
  let ty2 = lift n_normal (ctx.ren2 inst.applied 0) in
  let sigma, lhs = make_lhs_cast env sigma info levels ty2 (EConstr.mkRel (n_normal + 1)) c1 in
  let c2 = EConstr.Vars.liftn n (n + 1) (ctx.ren2 (forded.constr levels.side1 extras) n) in
  let rhs = EConstr.it_mkLambda_or_LetIn c2 ctx.args2 in
  let refl = forded_reflexive_instance info inst levels.side1 extras i in
  let refl = List.map (fun c -> ctx.ren1 c n_normal) refl in
  let rhs = EConstr.Vars.substl (EConstr.Vars.subst_of_rel_context_instance_list forded_args1 refl) rhs in
  (* The indices of the first instance are not bound by the pattern, but they are determined by the
     type of the constructor. They are at the even positions in the context of hypotheses. *)
  let n_indices = List.length inst.indices in
  let ignored k =
    let k = k - n_normal - 1 in
    k > 0 && k <= 2 * n_indices && Int.equal (k mod 2) 0
  in
  let sigma, subst = evar_ctxt ~ignored env sigma ctxt in
  let bound = instance_of_double_levels info { levels with extras = [||] } in
  declare_rewrite_rule ?loc sigma bound (add_prefix "rewrite_" normal.name "")
    (EConstr.Vars.substl subst lhs) (EConstr.Vars.substl subst rhs)

(** For a parameterless type, casting is the identity.
    This rule subsumes the ones about the constructors. *)
let declare_identity_rule ?loc info =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let sigma, inst, levels = fresh_double_levels env sigma info in
  let ty = inst.applied in
  let ctxt = [
    LocalAssum (Context.make_annot (Name (Id.of_string "x")) EConstr.ERelevance.relevant, ty);
    LocalAssum (mk_annot "e", make_obseqU levels.univ ty ty);
  ] in
  let sigma, subst = evar_ctxt ~ignored:(fun k -> Int.equal k 2) env sigma ctxt in
  let lhs = make_cast levels.univ ty ty (EConstr.mkRel 2) (EConstr.mkRel 1) in
  let name = (snd (Inductive.lookup_mind_specif env info.ind)).mind_typename in
  declare_rewrite_rule ?loc sigma [| fst levels.univ; snd levels.univ |] (add_prefix "rewrite_" name "")
    (EConstr.Vars.substl subst lhs) (EConstr.Vars.substl subst (EConstr.mkRel 1))

(** * Relating the forded constructors to the normal ones *)

(** The indices followed by the inductive type, in a context `params ; indices ; wk` *)
let ind_telescope inst wk =
  let na = Context.make_annot Anonymous EConstr.ERelevance.relevant in
  EConstr.Vars.smash_rel_context
    (EConstr.Vars.lift_rel_context (wk + List.length inst.indices)
       (LocalAssum (na, inst.applied) :: inst.indices))

(** The levels of the above telescope, for [make_ap_ty] *)
let ind_telescope_levels info levels extras univ =
  match get_index_levels info levels extras with
  | [] -> assert false
  | u0 :: us -> u0, List.map (fun u -> u, Option.get (get_next_level info extras)) us @ [univ]

type forded_eq = {
  actual : EConstr.t list;    (** the indices of c_cast *)
  expected : EConstr.t list;  (** the indices of c *)
  eqs : EConstr.t list;       (** the equalities between them *)
  forded : EConstr.t;
  normal : EConstr.t;
  forded_ctxt : EConstr.rel_context;
}

(** All the terms live in `params ; indices ; args ; forded args` *)
let make_forded_eq info inst levels extras i cst =
  let normal = normal_constructor info inst i in
  let forded = forded_constructor info inst levels extras i cst in
  let n = List.length forded.args in
  let n_forded = n - List.length normal.args in
  { actual = rel_list n inst.indices;
    expected = List.map (lift n_forded) (Array.to_list inst.constructors.(i).cs_concl_realargs);
    eqs = rel_list 0 (List.firstn n_forded forded.args);
    forded = forded.constr levels extras;
    normal = lift n_forded (normal.constr levels extras);
    forded_ctxt = forded.args @ inst.indices @ inst.params;
  }

let forded_eq_name info i = add_prefix "" (forded_name info i) "_eq"

(** c_cast params indices args eqs => c params args, when the indices are convertible to those of c *)
let declare_forded_to_normal ?loc info i cst =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let sigma, levels = fresh_ind_levels sigma info.kind in
  let inst = instantiate_ind env info.ind info.kind levels in
  let sigma, extras = fresh_extra_levels env sigma info inst levels in
  let c = make_forded_eq info inst levels extras i cst in
  let n = List.length c.forded_ctxt - List.length inst.params in
  let sigma, subst = evar_ctxt ~ignored:(fun _ -> false) env sigma c.forded_ctxt in
  let substl = EConstr.Vars.substl subst in
  let equalities = List.map2 (fun x y -> substl x, substl y) c.expected c.actual in
  let rhs_ty =
    let family = lift_inductive_family n inst.family in
    substl (mkAppliedInd (make_ind_type (family, c.expected)))
  in
  let bound = if Array.is_empty info.global_levels then Array.append levels extras else levels in
  declare_rewrite_rule ?loc ~rhs_ty ~equalities sigma bound
    (add_prefix "rewrite_" (forded_name info i) "_refl") (substl c.forded) (substl c.normal)

(** Up to the equality of their types, c_cast params indices args eqs ~ c params args. The previous rule
    only gives it when the indices are convertible. *)
let declare_forded_eq ?loc info i cst =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let sigma, inst, levels = fresh_double_levels ~one_side:true env sigma info in
  let sigma, extras = fresh_extra_levels env sigma info inst levels.side1 in
  let c = make_forded_eq info inst levels.side1 extras i cst in
  let n = List.length c.forded_ctxt - List.length inst.indices - List.length inst.params in
  let eq_ty = make_ap_ty (ind_telescope inst n)
      (ind_telescope_levels info levels.side1 extras levels.univ) c.actual c.expected c.eqs
  in
  let ty0 = lift n inst.applied in
  let ty1 =
    let family = lift_inductive_family (n + List.length inst.indices) inst.family in
    mkAppliedInd (make_ind_type (family, c.expected))
  in
  let ty = make_obseq (fst levels.univ) ty1 (make_cast levels.univ ty0 ty1 eq_ty c.forded) c.normal in
  declare_poly ?loc ~symbol:false sigma
    (instance_of_double_levels info { levels with extras })
    (forded_eq_name info i) (EConstr.it_mkProd_or_LetIn ty c.forded_ctxt)

(** match c_cast params indices args eqs return P with ... | c args => b | ... end
    => cast (P t (c params args)) (P indices (c_cast params indices args eqs)) _ b
    where t are the indices of c. *)
let declare_forded_match_rule ?loc info i cst eq_cst =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let sigma, levels = fresh_ind_levels sigma info.kind in
  let inst = instantiate_ind env info.ind info.kind levels in
  let sigma, extras = fresh_extra_levels env sigma info inst levels in
  let case_univs = case_univs () in
  let univ =
    let env = EConstr.push_rel_context (inst.indices @ inst.params) env in
    match level_of_sort sigma (Retyping.get_sort_of env sigma inst.applied) with
    | Some l -> l, snd case_univs
    | None -> case_univs
  in
  let c = make_forded_eq info inst levels extras i cst in
  let n = List.length c.forded_ctxt - List.length inst.indices - List.length inst.params in
  (* From now on, everything is closed *)
  let sigma, subst = evar_ctxt ~ignored:(fun _ -> false) env sigma c.forded_ctxt in
  let substl = EConstr.Vars.substl subst in
  let family =
    let family = lift_inductive_family (n + List.length inst.indices) inst.family in
    substnl_ind_family subst 0 family
  in
  let actual = List.map substl c.actual and expected = List.map substl c.expected in
  let forded = substl c.forded and normal = substl c.normal in
  (* return predicate *)
  let arity = make_arity_signature env sigma true family in
  let sigma, pred = evar_in_context env sigma "P" arity (mk_type (fst case_univs)) in
  let pred_at indices c =
    EConstr.Vars.substl (EConstr.Vars.subst_of_rel_context_instance_list arity (indices @ [c])) pred
  in
  (* branches *)
  let constructors = get_constructors env family in
  let do_branch sigma cs =
    let args = Namegen.name_context env sigma cs.cs_args in
    let ty = pred_at (Array.to_list cs.cs_concl_realargs) (build_dependent_constructor cs) in
    let sigma, ev = evar_in_context env sigma (Id.to_string cs.cs_name) args ty in
    sigma, (ev, EConstr.it_mkLambda_or_LetIn ev args)
  in
  let sigma, branches = Array.fold_left_map do_branch sigma constructors in
  (* match statement *)
  let lhs =
    make_case_or_project env sigma (make_ind_type (family, actual))
      (make_case_info env info.ind Constr.MatchStyle)
      (EConstr.it_mkLambda_or_LetIn pred arity, EConstr.ERelevance.relevant)
      forded (Array.map snd branches)
  in
  (* equality between the two instances of the predicate *)
  let eq =
    let telescope = EConstr.Vars.substl_rel_context subst (ind_telescope inst n) in
    let pred =
      let na = Context.make_annot Anonymous EConstr.ERelevance.relevant in
      let inst = rel_list 0 telescope in
      LocalAssum (na, EConstr.Vars.substl (EConstr.Vars.subst_of_rel_context_instance_list arity inst) pred)
    in
    let u0, us = ind_telescope_levels info levels extras univ in
    let forded_eq =
      let levels = instance_of_double_levels info { side1 = levels; side2 = [||]; extras; univ } in
      substl (mk_const eq_cst levels (Context.Rel.instance EConstr.mkRel 0 c.forded_ctxt))
    in
    make_ap_ty (pred :: telescope) (u0, us @ [case_univs])
      (actual @ [forded]) (expected @ [normal]) (List.map substl c.eqs @ [forded_eq])
  in
  let ty0 = pred_at actual forded and ty1 = pred_at expected normal in
  (* branch for the normal constructor instantiated with the arguments of the forded one *)
  let branch =
    let cs = constructors.(i) in
    let n_forded = List.length c.eqs in
    let args = List.map substl (rel_list n_forded inst.constructors.(i).cs_args) in
    EConstr.Vars.substl (EConstr.Vars.subst_of_rel_context_instance_list cs.cs_args args) (fst branches.(i))
  in
  let rhs = make_cast case_univs ty1 ty0 (make_symU case_univs ty0 ty1 eq) branch in
  let bound = if Array.is_empty info.global_levels then Array.append levels extras else levels in
  declare_rewrite_rule ?loc sigma bound (add_prefix "match_" (forded_name info i) "") lhs rhs

(** * Main function *)

let get_ind_info ind =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  let mib, mip = Inductive.lookup_mind_specif env ind in
  let kind = match mib.mind_universes, mib.mind_template with
    | _, Some t -> Template (snd (UVars.Instance.to_array t.template_defaults))
    | Declarations.Monomorphic, None -> Mono
    | Declarations.Polymorphic auctx, None -> Poly auctx
  in
  let sigma, levels = fresh_ind_levels sigma kind in
  let inst = instantiate_ind env ind kind levels in
  let () =
    let env = EConstr.push_rel_context (inst.indices @ inst.params) env in
    if EConstr.ESorts.is_prop sigma (Retyping.get_sort_of env sigma inst.applied) then prop_error ()
  in
  let sorts = sorts_of_context env sigma inst.params (EConstr.Vars.smash_rel_context inst.indices) in
  let n_indices = List.length sorts in
  let () = if n_indices > max_indices then
    user_err Pp.(str "Observational inductives with more than " ++ int max_indices ++
                 str " indices are not supported yet.")
  in
  let index_level s =
    if EConstr.ESorts.is_sprop sigma s then
      user_err Pp.(str "Observational inductives with an index in SProp are not supported yet.");
    match level_of_sort sigma s with
    | None -> Above
    | Some l ->
      match Array.findi (fun _ l' -> Univ.Level.equal l l') levels with
      | Some i -> Instance i
      | None -> Fixed l
  in
  let index_levels = List.map index_level sorts in
  let extra_levels =
    (if List.exists (function Above -> true | Fixed _ | Instance _ -> false) index_levels then 1 else 0)
    + (if n_indices >= 2 then 1 else 0)
  in
  let info = { ind; kind; consnames = mip.mind_consnames; index_levels; extra_levels; global_levels = [||] } in
  match kind with
  | Mono when extra_levels > 0 ->
    let sigma, extras = fresh_extra_levels env sigma info inst levels in
    let ctx = Evd.universe_context_set sigma in
    let ctx, subst = UnivGen.globalize_context_set ctx in
    let () = Global.push_context_set ctx in
    { info with global_levels = Array.map (UVars.subst_univs_level_level subst) extras }
  | Mono | Poly _ | Template _ -> info

let declare_one_constructor ?loc info i =
  let declare c =
    let env = Global.env () in
    let sigma = Evd.from_env env in
    let sigma, inst, levels = fresh_double_levels env sigma info in
    let sigma, extras = match info.index_levels with
      | [] -> sigma, [||]
      | _ -> fresh_extra_levels env sigma info inst levels.side1
    in
    let c = c inst levels.side1 extras in
    declare_obs_eqs ?loc env sigma info inst { levels with extras } c
  in
  match info.index_levels with
  | [] ->
    let c inst _ _ = normal_constructor info inst i in
    let axioms = declare c in
    if not (is_closed_type info) then declare_cast_rule ?loc info axioms c
  | _ :: _ ->
    (* do the fording translation *)
    let cst = declare_forded_constructor ?loc info i in
    let c inst levels extras = forded_constructor info inst levels extras i cst in
    (* the observational axioms + the rewrite rule for cast on the forded constructor *)
    let axioms = declare c in
    declare_cast_rule ?loc info axioms c;
    (* relating the normal constructor to the forded constructor *)
    declare_normal_to_forded ?loc info i axioms cst;
    declare_forded_to_normal ?loc info i cst;
    let eq_cst = declare_forded_eq ?loc info i cst in
    (* reduction of match on the forded constructor *)
    declare_forded_match_rule ?loc info i cst eq_cst

let warn_section =
  CWarnings.create ~name:"observational-in-section" ~category:CWarnings.CoreCategories.rewrite_rules
    Pp.(fun () -> strbrk "Rewrite rules cannot be declared in sections, hence the computation rules of the \
                          observational cast are not generated for this inductive type.")

let warn_sort_poly =
  CWarnings.create ~name:"observational-sort-polymorphism" ~category:CWarnings.CoreCategories.rewrite_rules
    Pp.(fun () -> strbrk "Observational inductives do not support sort polymorphism yet, hence the computation \
                          rules of the observational cast are not generated for this inductive type.")

let declare_inductive_observational_data ?loc ind =
  let env = Global.env () in
  let mib, mip = Inductive.lookup_mind_specif env ind in
  let n_qualities = fst (UVars.AbstractContext.size (Declareops.inductive_polymorphic_context mib)) in
  match mip.mind_relevance with
  | Sorts.Irrelevant -> ()
  | Sorts.RelevanceVar _ -> warn_sort_poly ?loc ()
  | Sorts.Relevant ->
    if not (Environ.rewrite_rules_allowed env) then
      user_err ?loc Pp.(strbrk "Observational inductives require rewrite rules, but they are not allowed." ++ spc () ++
                        strbrk "Use the flag \"-allow-rewrite-rules\" to allow them.");
    if mib.mind_finite = Declarations.CoFinite then
      user_err ?loc Pp.(str "Observational coinductive types are not supported yet.");
    if n_qualities > 0 then warn_sort_poly ?loc ()
    else if Global.sections_are_opened () then warn_section ?loc ()
    else
      let info = get_ind_info ind in
      Array.iteri (fun i _ -> declare_one_constructor ?loc info i) info.consnames;
      if is_closed_type info then declare_identity_rule ?loc info

(** * Equivalences *)

(** Rewrite rule for cast between two inductives related by an equivalence:

      cast@{u v} A B _ ?t ==> fwd ?t

    where [fwd : A -> B] is closed *)
let declare_equivalence_cast_rule ?loc ~name indA indB fwd =
  let env = Global.env () in
  if not (Environ.rewrite_rules_allowed env) then
    raise Environ.(RewriteRulesNotAllowed Rule);
  let sigma = Evd.from_env env in
  let sigma, u = new_level sigma in
  let sigma, v = new_level sigma in
  let sigma = lt_level sigma u v in
  let mk_ind ind = EConstr.mkIndU (ind, EConstr.EInstance.empty) in
  let tyA = mk_ind indA and tyB = mk_ind indB in
  let ctxt = [
    LocalAssum (Context.make_annot (Name (Id.of_string "x")) EConstr.ERelevance.relevant, tyA);
    LocalAssum (mk_annot "e", make_obseqU (u, v) tyA tyB);
  ] in
  let sigma, subst = evar_ctxt ~ignored:(fun k -> Int.equal k 2) env sigma ctxt in
  let lhs = make_cast (u, v) tyA tyB (EConstr.mkRel 2) (EConstr.mkRel 1) in
  let rhs = Reductionops.nf_beta env sigma (EConstr.mkApp (EConstr.of_constr fwd, [| EConstr.mkRel 1 |])) in
  declare_rewrite_rule ?loc sigma [| u; v |] name
    (EConstr.Vars.substl subst lhs) (EConstr.Vars.substl subst rhs)
