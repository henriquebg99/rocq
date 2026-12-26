(* -*- mode: coq; coq-prog-args: ("-allow-rewrite-rules") -*- *)

(* The replacement of a rule cannot use the universe levels and sorts of the pattern that the rule
   does not declare, since the pattern does not bind them. The first one was accepted, leaving a
   dangling variable in the rule, and the others raised an anomaly. *)

Set Universe Polymorphism.

(* Not cumulative, so that the replacement has to use the level of the pattern *)
Symbol T@{u} : Set.
Symbol t@{u} : T@{u}.
Symbol f@{u} : T@{u} -> nat.
Symbol g@{u} : T@{u} -> nat.
Symbol f2@{u v} : T@{u} -> T@{v} -> nat.

Fail Rewrite Rule r := f ?x => g ?x. (* Universe level variable ... appears in the replacement but is not declared by the rule. *)
Fail Rewrite Rule r := f2 ?x ?y => g ?x.
Fail Rewrite Rule r := f2 ?x ?y => g ?y.
Fail Rewrite Rule r := @{a+} |- f2@{a _} ?x ?y => g ?y.

Rewrite Rule f_rule := @{a} |- f@{a} ?x => g ?x.
Check eq_refl : f t = g t.
Definition f_t@{u} : f t@{u} = g t@{u} := eq_refl.
(* The other levels do not have to be declared when the replacement does not use them *)
Rewrite Rule f2_rule := @{a+} |- f2@{_ a} ?x ?y => g ?y.
Definition f2_t@{u v} : f2 t@{u} t@{v} = g t@{v} := eq_refl.

Symbol V@{s;} : Set.
Symbol v@{s;} : V@{s;}.
Symbol p@{s;} : V@{s;} -> nat.
Symbol p2@{s s';} : V@{s;} -> V@{s';} -> nat.
Symbol k : forall A : Set, A -> nat.

Fail #[universes(collapse_sort_variables=no)] Rewrite Rule r := p ?x => k _ ?x. (* Sort variable ... appears in the replacement but is not declared by the rule. *)
Fail #[universes(collapse_sort_variables=no)] Rewrite Rule r := p2 ?x ?y => k _ ?x.
Fail #[universes(collapse_sort_variables=no)] Rewrite Rule r := p2 ?x ?y => k _ ?y.

#[universes(collapse_sort_variables=no)] Rewrite Rule p_rule := @{s;} |- p@{s;} ?x => k _ ?x.
Definition p_v@{s;} : p v@{s;} = k _ v@{s;} := eq_refl.
