(* The replacement of each rule *_two uses the second level or sort that the
   rule declares. The rules *_one have the same pattern variable, but declare
   a single level or sort. *)

Set Universe Polymorphism.

Inductive unit : Set := tt.

Symbol T@{u} : Set.
Symbol f@{u} : forall _ : T@{u}, unit.
Symbol f2@{u v} : forall _ : T@{v}, unit.
Symbol g@{u} : forall _ : T@{u}, unit.

Rewrite Rule level_one := @{a} |- f@{a} ?x => g@{a} ?x.
Rewrite Rule level_two := @{a b} |- f2@{a b} ?x => g@{b} ?x.

Symbol V@{s;} : Set.
Symbol p@{s;} : forall _ : V@{s;}, unit.
Symbol p2@{s s';} : forall _ : V@{s';}, unit.
Symbol k@{s;} : forall _ : V@{s;}, unit.

Rewrite Rule sort_one := @{s;} |- p@{s;} ?x => k@{s;} ?x.
Rewrite Rule sort_two := @{s s';} |- p2@{s s';} ?x => k@{s';} ?x.
