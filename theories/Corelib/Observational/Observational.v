(* -*- mode: coq; coq-prog-args: ("-allow-rewrite-rules") -*- *)

(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** * The observational equality

    This file provides the primitives of observational type theory, following
    "Observational Equality Meets CIC" (L. Pujet, Y. Leray, N. Tabareau): a proof-irrelevant
    equality [obseq], and an operator [cast] which transports along equalities between types
    and computes by recursion on the types, thanks to rewrite rules.

    The option [Observational Inductives] extends them to the inductive types that are
    declared while it is set. It finds the constants below by their registered names.

    Both this file and [Observational Inductives] need the flag [-allow-rewrite-rules].

    Universe instances only contain levels, so that a constant which mentions an equality
    between types in [Type@{u}] needs a second level [v], with [u < v], for the type of
    [Type@{u}] itself. *)

Set Universe Polymorphism.

(** [u] is irrelevant: the equalities at two different levels are convertible. *)

Cumulative Inductive obseq@{*u} (A : Type@{u}) (a : A) : forall (b : A), SProp :=
| obseq_refl : obseq A a a.

Notation "a ~ b" := (obseq _ a b) (at level 50).
Arguments obseq {A} a _.
Arguments obseq_refl {A a} , [A] a.

Definition obseq_trans {A : Type} {a b c : A} (e : a ~ b) (e' : b ~ c) : a ~ c :=
  obseq_sind _ b (fun X _ => a ~ X) e c e'.
Notation "e @@@ f" := (obseq_trans e f) (at level 40, left associativity, only parsing).

Definition obseq_sym {A : Type} {a b : A} (e : a ~ b) : b ~ a :=
  obseq_sind _ a (fun X _ => X ~ a) obseq_refl b e.

(** ** Type casting *)

Symbol cast@{u v | u < v} : forall (A B : Type@{u}), @obseq@{v} Type@{u} A B -> A -> B.
Notation "e # a" := (cast _ _ e a) (at level 55, only parsing).

(** We do not want to use sort polymorphism for [cast], to avoid useless (and potentially
    looping) computations in [SProp]. *)

Definition cast_prop@{v | Set < v} (A B : SProp) (e : @obseq@{v} SProp A B) (a : A) : B :=
  obseq_sind SProp A (fun X _ => X) a B e.
Notation "e #% a" := (cast_prop _ _ e a) (at level 40, only parsing).

(** Casting between two convertible types is the identity. *)

Rewrite Rule cast_id := cast ?A ?A _ ?t => ?t.

Definition cast_refl@{u v | u < v} (A : Type@{u}) (e : @obseq@{v} Type@{u} A A) (a : A) :
  @obseq@{u} A (cast@{u v} A A e a) a := obseq_refl.

(** The sorts without universe level have no parts to compare, for them the rule is linear. *)

Rewrite Rules cast_sort :=
| cast SProp SProp _ ?A => ?A
| cast Prop Prop _ ?A => ?A
| cast Set Set _ ?A => ?A.

(** Likewise for the inductive types without parameters and indices of the prelude. *)

Rewrite Rules cast_ground :=
| cast Empty_set Empty_set _ ?x => ?x
| cast unit unit _ ?x => ?x
| cast bool bool _ ?x => ?x
| cast nat nat _ ?x => ?x
| cast comparison comparison _ ?x => ?x.

(** The rules for [match] on an indexed inductive type cast the branch to the expected return
    type. A pattern cannot bind the universe of the return type, thus these casts are all done
    at the following levels. *)

Monomorphic Universes case_u case_v.
Monomorphic Constraint case_u < case_v.
Monomorphic Definition case_cast := cast@{case_u case_v}.

(** ** Congruence and elimination principles

    We can use [cast] to derive large elimination principles for [obseq]. *)

Definition ap {A B} (f : A -> B) {x y} (e : x ~ y) : f x ~ f y :=
  obseq_sind _ x (fun y _ => f x ~ f y) obseq_refl _ e.

Definition apd {A} {a} (P : forall b : A, a ~ b -> Type) (b : A) (e : a ~ b) : (P a obseq_refl) ~ (P b e) :=
  obseq_sind _ a (fun b e => (P a obseq_refl) ~ (P b e)) obseq_refl b e.

Definition obseq_rect@{u v w | v < w} : forall (A : Type@{u}) (a : A) (P : forall b : A, obseq@{u} a b -> Type@{v}),
    P a obseq_refl@{u} -> forall (b : A) (e : obseq@{u} a b), P b e :=
  fun A a P t b e => cast@{v w} (P a obseq_refl) (P b e) (apd P b e) t.

Definition obseq_rec@{u w | Set < w} : forall (A : Type@{u}) (a : A) (P : forall b : A, obseq@{u} a b -> Set),
    P a obseq_refl@{u} -> forall (b : A) (e : obseq@{u} a b), P b e :=
  fun A a P t b e => cast@{Set w} (P a obseq_refl) (P b e) (apd P b e) t.

(** The [Prop] eliminator is an axiom.
    The observational equality should not be used with [Prop] anyway. *)

Axiom obseq_ind@{u} : forall (A : Type@{u}) (a : A) (P : forall b : A, obseq@{u} a b -> Prop),
    P a obseq_refl@{u} -> forall (b : A) (e : obseq@{u} a b), P b e.

(** ** Observational equality of dependent products

    [u] and [v] are the levels of the domain and of the codomain, [w] the one of the product. *)

Axiom obseq_forall_1@{u v w u' w' | u <= w, v <= w, u < u', w < w'} :
  forall {A A' : Type@{u}} {B : A -> Type@{v}} {B' : A' -> Type@{v}},
    @obseq@{w'} Type@{w} (forall (x : A), B x) (forall (x : A'), B' x) -> @obseq@{u'} Type@{u} A' A.

Axiom obseq_forall_2@{u v w u' v' w' | u <= w, v <= w, u < u', v < v', w < w'} :
  forall {A A' : Type@{u}} {B : A -> Type@{v}} {B' : A' -> Type@{v}}
         (e : @obseq@{w'} Type@{w} (forall (x : A), B x) (forall (x : A'), B' x)) (x : A'),
    @obseq@{v'} Type@{v} (B (cast@{u u'} A' A (obseq_forall_1@{u v w u' w'} e) x)) (B' x).

Axiom funext@{s; u v w | u <= w, v <= w} :
  forall {A : Univ@{s ; u}} {B : A -> Type@{v}} (f g : forall x : A, B x),
    (forall x : A, @obseq@{v} (B x) (f x) (g x)) -> @obseq@{w} (forall x : A, B x) f g.

Rewrite Rule cast_pi :=
| @{u v+|+} |- cast@{u v} (forall (x : ?A), ?B) (forall (x : ?A'), ?B') ?e ?f
   => fun (x : ?A') =>
        cast@{u v} ?B@{x := cast@{u v} ?A' ?A (obseq_forall_1@{u u u v v} ?e) x}
                   ?B'@{x := x}
                   (obseq_forall_2@{u u u v v v} ?e x)
                   (?f (cast@{u v} ?A' ?A (obseq_forall_1@{u u u v v} ?e) x)).

(** ** Observational equality of strict propositions *)

Axiom propext : forall {A B : SProp}, (A -> B) -> (B -> A) -> A ~ B.

(** ** Equalities between telescopes

    Those are needed in the Fording translation of indexed inductive types, to avoid the use of
    a heterogeneous equality. Here we only prove them up to [ap_ty5], meaning that we can handle
    4 indices at most.

    The universe instance of [ap_ty<n>] is made of the level of the first type, followed by
    the level of each other type and the next level for the equalities in its universe. *)

Definition ap_ty1@{a b b' | b < b'}
  (A : Type@{a})
  (B : forall (a : A), Type@{b})
  (a0 : A) (a1 : A) (ae : a0 ~ a1)
  : @obseq@{b'} Type@{b} (B a0) (B a1) :=
  obseq_sind A a0
    (fun a2 ah =>
       @obseq@{b'} Type@{b} (B a0) (B a2))
    obseq_refl a1 ae.

Definition ap_ty2@{a b b' c c' | b < b', c < c'}
  (A : Type@{a})
  (B : forall (a : A), Type@{b})
  (C : forall (a : A) (b : B a), Type@{c})
  (a0 : A) (a1 : A) (ae : a0 ~ a1)
  (b0 : B a0) (b1 : B a1) (be : cast@{b b'} (B a0) (B a1) (ap_ty1@{a b b'} A B a0 a1 ae) b0 ~ b1)
  : @obseq@{c'} Type@{c} (C a0 b0) (C a1 b1) :=
  obseq_sind A a0
    (fun a2 ah =>
       forall (b2 : B a2) (bh : cast@{b b'} (B a0) (B a2) (ap_ty1@{a b b'} A B a0 a2 ah) b0 ~ b2),
         @obseq@{c'} Type@{c} (C a0 b0) (C a2 b2))
    (fun b2 bh => ap_ty1@{b c c'} (B a0) (C a0) b0 b2 (obseq_sym (cast_refl@{b b'} (B a0) _ b0) @@@ bh))
    a1 ae b1 be.

Definition ap_ty3@{a b b' c c' d d' | b < b', c < c', d < d'}
  (A : Type@{a})
  (B : forall (a : A), Type@{b})
  (C : forall (a : A) (b : B a), Type@{c})
  (D : forall (a : A) (b : B a) (c : C a b), Type@{d})
  (a0 : A) (a1 : A) (ae : a0 ~ a1)
  (b0 : B a0) (b1 : B a1) (be : cast@{b b'} (B a0) (B a1) (ap_ty1@{a b b'} A B a0 a1 ae) b0 ~ b1)
  (c0 : C a0 b0) (c1 : C a1 b1) (ce : cast@{c c'} (C a0 b0) (C a1 b1) (ap_ty2@{a b b' c c'} A B C a0 a1 ae b0 b1 be) c0 ~ c1)
  : @obseq@{d'} Type@{d} (D a0 b0 c0) (D a1 b1 c1) :=
  obseq_sind A a0
    (fun a2 ah =>
       forall (b2 : B a2) (bh : cast@{b b'} (B a0) (B a2) (ap_ty1@{a b b'} A B a0 a2 ah) b0 ~ b2)
         (c2 : C a2 b2) (ch : cast@{c c'} (C a0 b0) (C a2 b2) (ap_ty2@{a b b' c c'} A B C a0 a2 ah b0 b2 bh) c0 ~ c2),
         @obseq@{d'} Type@{d} (D a0 b0 c0) (D a2 b2 c2))
    (fun b2 bh c2 ch => ap_ty2@{b c c' d d'} (B a0) (C a0) (D a0) b0 b2 (obseq_sym (cast_refl@{b b'} (B a0) _ b0) @@@ bh) c0 c2 ch)
    a1 ae b1 be c1 ce.

Definition ap_ty4@{a b b' c c' d d' e e' | b < b', c < c', d < d', e < e'}
  (A : Type@{a})
  (B : forall (a : A), Type@{b})
  (C : forall (a : A) (b : B a), Type@{c})
  (D : forall (a : A) (b : B a) (c : C a b), Type@{d})
  (E : forall (a : A) (b : B a) (c : C a b) (d : D a b c), Type@{e})
  (a0 : A) (a1 : A) (ae : a0 ~ a1)
  (b0 : B a0) (b1 : B a1) (be : cast@{b b'} (B a0) (B a1) (ap_ty1@{a b b'} A B a0 a1 ae) b0 ~ b1)
  (c0 : C a0 b0) (c1 : C a1 b1) (ce : cast@{c c'} (C a0 b0) (C a1 b1) (ap_ty2@{a b b' c c'} A B C a0 a1 ae b0 b1 be) c0 ~ c1)
  (d0 : D a0 b0 c0) (d1 : D a1 b1 c1) (de : cast@{d d'} (D a0 b0 c0) (D a1 b1 c1) (ap_ty3@{a b b' c c' d d'} A B C D a0 a1 ae b0 b1 be c0 c1 ce) d0 ~ d1)
  : @obseq@{e'} Type@{e} (E a0 b0 c0 d0) (E a1 b1 c1 d1) :=
  obseq_sind A a0
    (fun a2 ah =>
       forall (b2 : B a2) (bh : cast@{b b'} (B a0) (B a2) (ap_ty1@{a b b'} A B a0 a2 ah) b0 ~ b2)
         (c2 : C a2 b2) (ch : cast@{c c'} (C a0 b0) (C a2 b2) (ap_ty2@{a b b' c c'} A B C a0 a2 ah b0 b2 bh) c0 ~ c2)
         (d2 : D a2 b2 c2) (dh : cast@{d d'} (D a0 b0 c0) (D a2 b2 c2) (ap_ty3@{a b b' c c' d d'} A B C D a0 a2 ah b0 b2 bh c0 c2 ch) d0 ~ d2),
         @obseq@{e'} Type@{e} (E a0 b0 c0 d0) (E a2 b2 c2 d2))
    (fun b2 bh c2 ch d2 dh => ap_ty3@{b c c' d d' e e'} (B a0) (C a0) (D a0) (E a0) b0 b2 (obseq_sym (cast_refl@{b b'} (B a0) _ b0) @@@ bh) c0 c2 ch d0 d2 dh)
    a1 ae b1 be c1 ce d1 de.

Definition ap_ty5@{a b b' c c' d d' e e' f f' | b < b', c < c', d < d', e < e', f < f'}
  (A : Type@{a})
  (B : forall (a : A), Type@{b})
  (C : forall (a : A) (b : B a), Type@{c})
  (D : forall (a : A) (b : B a) (c : C a b), Type@{d})
  (E : forall (a : A) (b : B a) (c : C a b) (d : D a b c), Type@{e})
  (F : forall (a : A) (b : B a) (c : C a b) (d : D a b c) (e : E a b c d), Type@{f})
  (a0 : A) (a1 : A) (ae : a0 ~ a1)
  (b0 : B a0) (b1 : B a1) (be : cast@{b b'} (B a0) (B a1) (ap_ty1@{a b b'} A B a0 a1 ae) b0 ~ b1)
  (c0 : C a0 b0) (c1 : C a1 b1) (ce : cast@{c c'} (C a0 b0) (C a1 b1) (ap_ty2@{a b b' c c'} A B C a0 a1 ae b0 b1 be) c0 ~ c1)
  (d0 : D a0 b0 c0) (d1 : D a1 b1 c1) (de : cast@{d d'} (D a0 b0 c0) (D a1 b1 c1) (ap_ty3@{a b b' c c' d d'} A B C D a0 a1 ae b0 b1 be c0 c1 ce) d0 ~ d1)
  (e0 : E a0 b0 c0 d0) (e1 : E a1 b1 c1 d1) (ee : cast@{e e'} (E a0 b0 c0 d0) (E a1 b1 c1 d1) (ap_ty4@{a b b' c c' d d' e e'} A B C D E a0 a1 ae b0 b1 be c0 c1 ce d0 d1 de) e0 ~ e1)
  : @obseq@{f'} Type@{f} (F a0 b0 c0 d0 e0) (F a1 b1 c1 d1 e1) :=
  obseq_sind A a0
    (fun a2 ah =>
       forall (b2 : B a2) (bh : cast@{b b'} (B a0) (B a2) (ap_ty1@{a b b'} A B a0 a2 ah) b0 ~ b2)
         (c2 : C a2 b2) (ch : cast@{c c'} (C a0 b0) (C a2 b2) (ap_ty2@{a b b' c c'} A B C a0 a2 ah b0 b2 bh) c0 ~ c2)
         (d2 : D a2 b2 c2) (dh : cast@{d d'} (D a0 b0 c0) (D a2 b2 c2) (ap_ty3@{a b b' c c' d d'} A B C D a0 a2 ah b0 b2 bh c0 c2 ch) d0 ~ d2)
         (e2 : E a2 b2 c2 d2) (eh : cast@{e e'} (E a0 b0 c0 d0) (E a2 b2 c2 d2) (ap_ty4@{a b b' c c' d d' e e'} A B C D E a0 a2 ah b0 b2 bh c0 c2 ch d0 d2 dh) e0 ~ e2),
         @obseq@{f'} Type@{f} (F a0 b0 c0 d0 e0) (F a2 b2 c2 d2 e2))
    (fun b2 bh c2 ch d2 dh e2 eh => ap_ty4@{b c c' d d' e e' f f'} (B a0) (C a0) (D a0) (E a0) (F a0) b0 b2 (obseq_sym (cast_refl@{b b'} (B a0) _ b0) @@@ bh) c0 c2 ch d0 d2 dh e0 e2 eh)
    a1 ae b1 be c1 ce d1 de e1 ee.

(** The names used by [Observational Inductives]. *)

Register obseq as core.obseq.type.
Register obseq_refl as core.obseq.refl.
Register obseq_sym as core.obseq.sym.
Register obseq_trans as core.obseq.trans.
Register ap as core.obseq.ap.
Register cast as core.obseq.cast.
Register cast_prop as core.obseq.cast_prop.
Register cast_refl as core.obseq.cast_refl.
Register case_cast as core.obseq.case_cast.
Register ap_ty1 as core.obseq.ap_ty1.
Register ap_ty2 as core.obseq.ap_ty2.
Register ap_ty3 as core.obseq.ap_ty3.
Register ap_ty4 as core.obseq.ap_ty4.
Register ap_ty5 as core.obseq.ap_ty5.
