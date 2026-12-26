val do_symbols : poly:PolyFlags.t -> unfold_fix:bool ->
  (Vernacexpr.coercion_flag * ((Names.lident * Constrexpr.universe_decl_expr option) list * Constrexpr.constr_expr)) list
  -> unit

val do_rules :
  ?collapse_sort_variables:bool ->
  Names.Id.t ->
  (Constrexpr.universe_decl_expr option * Constrexpr.constr_expr * Constrexpr.constr_expr) list ->
  unit

val make_rule :
  ?lhs_loc:Loc.t -> ?rhs_loc:Loc.t ->
  ?missing_constraints:(Pp.t -> unit) ->
  ?equalities:(EConstr.t * EConstr.t) list ->
  poly:PolyFlags.t ->
  Environ.env -> Evd.evar_map -> UState.universe_decl ->
  EConstr.t -> (Evd.evar_map -> Evd.evar_map * EConstr.t) ->
  Names.Constant.t * Declarations.machine_rewrite_rule
(** [make_rule env sigma udecl lhs make_rhs] builds a rewrite rule from terms. The pattern variables
    are the evars of [lhs] created with [~rrpat:true]. The universes of [udecl] are bound by the
    rule, each of them must appear exactly once in [lhs], in a universe instance or in a sort.
    [make_rhs] produces the replacement term. [missing_constraints] is called when its universe
    constraints are not implied by the ones of [lhs], the default is to emit a warning.
    [equalities] are side conditions on the pattern variables: the rule only applies if the members of
    each pair, which should be well-typed, are convertible. There is no syntax for them. *)
