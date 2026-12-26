(* -*- mode: coq; coq-prog-args: ("-allow-rewrite-rules") -*- *)

(* Observational equality, and the option [Observational Inductives] *)

Require Import Corelib.Observational.Observational.

(** * Computation on sorts and dependent products *)

Lemma cast_fun (e : (nat -> nat) ~ (nat -> nat)) :
  cast _ _ e (fun x : nat => x) ~ (fun x : nat => x).
Proof. exact obseq_refl. Qed.

(* Casting between convertible types is the identity, for any type *)
Lemma cast_var (A : Set) (e : (A -> A) ~ (A -> A)) (f : A -> A) : cast _ _ e f ~ f.
Proof. exact obseq_refl. Qed.

Lemma cast_dom (A A' B : Type) (e : (A -> B) ~ (A' -> B)) (f : A -> B) (x : A') :
  cast _ _ e f x ~ f (cast _ _ (obseq_forall_1 e) x).
Proof. exact obseq_refl. Qed.

Lemma cast_conv (P : nat -> Set) (n : nat) (e : P (1 + n) ~ P (S n)) (a : P (S n)) : cast _ _ e a ~ a.
Proof. exact obseq_refl. Qed.

Lemma cast_unif (A : Set) (e : A ~ A) (a : A) : exists x, cast A A e x = a.
Proof. eexists. reflexivity. Qed.

(* All the reductions, also under binders *)
Goal forall (P : nat -> Set) (n : nat) (e : P n ~ P n) (a : P n), cast _ _ e a = a.
Proof.
  intros.
  assert_succeeds (lazy; match goal with |- a = a => idtac end).
  assert_succeeds (cbv; match goal with |- a = a => idtac end).
  assert_succeeds (cbn; match goal with |- a = a => idtac end).
  assert_succeeds (simpl; match goal with |- a = a => idtac end).
  revert P n e a.
  assert_succeeds (lazy; match goal with |- forall P n e a, a = a => idtac end).
  assert_succeeds (cbv; match goal with |- forall P n e a, a = a => idtac end).
  assert_succeeds (cbn; match goal with |- forall P n e a, a = a => idtac end).
  reflexivity.
Qed.

(* Casting between different types is stuck *)
Fail Check fun (A B : Set) (e : A ~ B) (P : B -> Set) (a : A) (b : B) (x : P b) => (x : P (cast A B e a)).
Goal forall (P : nat -> Set) (m n : nat) (e : P m ~ P n) (a : P m), cast _ _ e a = cast _ _ e a.
Proof. cbv. match goal with |- forall P m n e a, cast _ _ _ _ = _ => idtac end. reflexivity. Qed.

(* Different terms are not identified *)
Fail Definition neg (A : Set) (e : (A -> A) ~ (A -> A)) (f g : A -> A) : cast _ _ e f ~ g :=
  ltac:(exact_no_check (@obseq_refl _ g)).

Set Observational Inductives.

(** * Inductive types without indices *)

Module Parameters.
  (* Template polymorphic *)
  Inductive list (A : Type) : Type := nil | cons (a : A) (l : list A).

  Lemma cast_cons (A B : Set) (e : list A ~ list B) a l :
    cast _ _ e (cons A a l) ~ cons B (cast _ _ (obseq_cons_0 _ _ e) a) (cast _ _ (obseq_cons_1 _ _ e a) l).
  Proof. exact obseq_refl. Qed.

  Inductive prod (A B : Type) : Type := pair (a : A) (b : B).

  Inductive box (A : Type) : Type := mk (a : A).

  Lemma cast_mk (A : Type) (e : box A ~ box A) (a : A) :
    cast _ _ e (mk _ a) ~ mk _ (cast _ _ (obseq_mk_0 _ _ e) a).
  Proof. exact obseq_refl. Qed.

  Inductive nest (A : Type) := cn (l : list (nest A)) (f : A -> nest A).

  (* No parameters: the cast is the identity *)
  Inductive tree := leaf | node (f : nat -> tree).

  Lemma cast_tree e x : cast tree tree e x ~ x.
  Proof. exact obseq_refl. Qed.

  Inductive big := bigc (A : Type) (a : A).

  (* Records *)
  Record sig (A : Type) (P : A -> Type) := ex { p1 : A; p2 : P p1 }.

  Set Primitive Projections.
  Set Warnings "-eta-in-pattern,-redex-in-rewrite-rules".
  Record psig (A : Type) (P : A -> Type) := pex { q1 : A; q2 : P q1 }.
  Unset Primitive Projections.
  Set Warnings "eta-in-pattern,redex-in-rewrite-rules".

  Lemma cast_q1 (A B : Set) P Q (e : psig A P ~ psig B Q) a l :
    q1 _ _ (cast _ _ e (pex A P a l)) ~ cast _ _ (obseq_pex_0 _ _ _ _ e) a.
  Proof. exact obseq_refl. Qed.
End Parameters.

(** * Indexed inductive types *)

Module Vectors.
  Inductive vect (A : Type) : nat -> Type :=
  | vnil : vect A 0
  | vcons : forall (a : A) (n : nat) (v : vect A n), vect A (S n).

  Fixpoint vect_length (A : Type) (n : nat) (v : vect A n) : nat :=
    match v with
    | vnil _ => 0
    | vcons _ _ m w => 1 + vect_length A m w
    end.

  Parameter A : Set.
  Parameter e01 : vect nat 0 ~ vect A 1.
  Parameter e23 : vect nat 2 ~ vect A 3.

  (* The equalities are named after the constructor, the last one is for the index *)
  Check fun (A B : Set) m n (e : vect A m ~ vect B n) => obseq_vcons_0 A B m n e : A ~ B.
  Check fun (A B : Set) m n (e : vect A m ~ vect B n) a k v => obseq_vcons_3 A B m n e a k v.

  Lemma length_nil : vect_length A 1 (cast _ _ e01 (vnil nat)) ~ 0.
  Proof. exact obseq_refl. Qed.

  Definition v : vect A 3 := cast (vect nat 2) (vect A 3) e23 (vcons nat 2 1 (vcons nat 3 0 (vnil nat))).

  (* Fixpoints go through the casted constructors *)
  Goal vect_length A 3 v = 2.
  Proof. cbv. match goal with |- 2 = 2 => idtac end. reflexivity. Qed.

  Goal vect_length A 3 v = 2.
  Proof. cbn. match goal with |- 2 = 2 => idtac end. reflexivity. Qed.

  Goal vect_length A 3 v = 2.
  Proof. lazy. match goal with |- 2 = 2 => idtac end. reflexivity. Qed.

  Check eq_refl : vect_length A 3 v = 2.

  (* A forded constructor whose indices are the expected ones is the constructor itself *)
  Check fun (A : Set) a n v (e : S n ~ S n) => eq_refl : vcons_cast A (S n) a n v e = vcons A a n v.
  Check fun (A : Set) a v (e : vect A (1 + 1) ~ vect A 2) => eq_refl : cast _ _ e (vcons A a 1 v) = vcons A a 1 v.
  Check fun (A : Set) (e : vect A 0 ~ vect A 0) => eq_refl : cast _ _ e (vnil A) = vnil A.
  Fail Check fun (A : Set) a m n v (e : m ~ S n) => eq_refl : vcons_cast A m a n v e = vcons A a n v.

  Goal forall (A : Set) a m n v (e : S n ~ S n) (e' : m ~ S n),
    (vcons_cast A (S n) a n v e, vcons_cast A m a n v e') = (vcons A a n v, vcons_cast A m a n v e').
  Proof.
    intros.
    assert_succeeds (lazy; match goal with |- ?a = ?a => idtac end).
    assert_succeeds (cbv; match goal with |- ?a = ?a => idtac end).
    assert_succeeds (cbn; match goal with |- ?a = ?a => idtac end).
    assert_succeeds (simpl; match goal with |- ?a = ?a => idtac end).
    reflexivity.
  Qed.

  Lemma length_same (e : vect nat 2 ~ vect nat 2) :
    vect_length nat 2 (cast _ _ e (vcons nat 1 1 (vcons nat 3 0 (vnil nat)))) = 2.
  Proof.
    assert_succeeds (lazy; match goal with |- 2 = 2 => idtac end).
    assert_succeeds (cbv; match goal with |- 2 = 2 => idtac end).
    assert_succeeds (cbn; match goal with |- 2 = 2 => idtac end).
    reflexivity.
  Qed.
End Vectors.

Module Families.
  Inductive fin : nat -> Set := FO n : fin (S n) | FS n (x : fin n) : fin (S n).

  Inductive even : nat -> Set := E0 : even 0 | ES n (o : odd n) : even (S n)
  with odd : nat -> Set := OS n (e : even n) : odd (S n).

  Inductive le2 : nat -> nat -> Set := l0 n : le2 0 n | lS m n (x : le2 m n) : le2 (S m) (S n).

  Parameter T : Type.
  Parameter Q : T -> Type.
  Inductive M (t : T) : Q t -> Type := cM q : M t q.

  Inductive i4 : nat -> nat -> nat -> nat -> Set := I4 : i4 0 0 0 0.

  Inductive empty : nat -> Type :=.

  (* let-ins and arguments in SProp *)
  Inductive li (A : Type) (n := 0) : forall m : nat, let k := m + n in Type :=
    cli (a : A) (z := a) (m : nat) (p : m ~ n) (e : z ~ a) : li A m.

  Inductive foo (A : Type) (x : A) : A -> Type := cfoo (P : SProp) (p : P) (y : A) : foo A x y.

  (* All the indices must be the expected ones *)
  Check fun m n x (e : S m ~ S m) (e' : S n ~ S n) => eq_refl : lS_cast (S m) (S n) m n x e e' = lS m n x.
  Fail Check fun k m n x (e : S m ~ S m) (e' : k ~ S n) => eq_refl : lS_cast (S m) k m n x e e' = lS m n x.

  (* The indices are compared under the binders of another pattern *)
  Symbol all : (forall m n, le2 m n -> le2 (S m) (S n)) -> bool.
  Rewrite Rule all_lS := all (fun m n x => lS m n x) => true.
  Goal all (fun m n x => lS_cast (S m) (S (0 + n)) m n x obseq_refl obseq_refl) = true.
  Proof.
    assert_succeeds (lazy; match goal with |- true = true => idtac end).
    assert_succeeds (cbv; match goal with |- true = true => idtac end).
    assert_succeeds (cbn; match goal with |- true = true => idtac end).
    reflexivity.
  Qed.
End Families.

(** * Universe polymorphism *)

Module Poly.
  Set Universe Polymorphism.

  Inductive sum@{u v} (A : Type@{u}) (B : Type@{v}) : Type@{max(u,v)} := inl (a : A) | inr (b : B).

  Inductive vec@{u} (A : Type@{u}) : nat -> Type@{u} :=
  | vnil : vec A 0 | vcons (a : A) n (v : vec A n) : vec A (S n).

  Inductive two@{u v} (A : Type@{u}) (B : A -> Type@{v}) : forall a, B a -> Type@{max(u,v)} :=
    mk2 a b : two A B a b.

  Cumulative Inductive csum@{u v} (A : Type@{u}) (B : Type@{v}) : Type@{max(u,v)} :=
    cinl (a : A) | cinr (b : B).

  (* The rules use the levels of the types in the cast, those of the constructor may be smaller *)
  Cumulative Inductive crel@{i j | i < j} (A : Type@{i}) : nat -> Type@{j} := cmk (R : A -> Type@{i}) : crel A 0.
  Definition up@{i i' j | i < j, i' < j, i <= i'} (A : Type@{i}) (R : A -> Type@{i}) : crel@{i' j} A 0 :=
    cmk@{i j} A R.
  Definition up_same@{i i' j k | i < j, i' < j, i <= i', j < k} (A : Type@{i}) (R : A -> Type@{i})
    (e : obseq@{k} (crel@{i' j} A 0) (crel@{i' j} A 0)) : cast _ _ e (up A R) ~ up A R := obseq_refl.

  Cumulative Inductive wrap@{i j | i < j} (A : Type@{i}) : Type@{j} := wmk (R : A -> Type@{i}).
  Definition wup@{i i' j | i < j, i' < j, i <= i'} (A : Type@{i}) (R : A -> Type@{i}) : wrap@{i' j} A :=
    wmk@{i j} A R.
  Definition wup_same@{i i' j k | i < j, i' < j, i <= i', j < k} (A : Type@{i}) (R : A -> Type@{i})
    (e : obseq@{k} (wrap@{i' j} A) (wrap@{i' j} A)) : cast _ _ e (wup A R) ~ wup A R := obseq_refl.
  Definition wup_cast@{i i' j k | i < j, i' < j, i <= i', j < k} (A B : Type@{i}) (R : A -> Type@{i})
    (e : obseq@{k} (wrap@{i' j} A) (wrap@{i' j} B)) :
    cast _ _ e (wup A R) ~ wmk@{i' j} B (cast _ _ (obseq_wmk_0@{i' j i' j j k} A B e) R) := obseq_refl.

  Inductive nopar := np0 | np1 (n : nat).

  Inductive big@{u v|u<v} : Type@{v} := bigc (A : Type@{u}) (a : A).

  (* See also bugs-nocoqchk/observational_applied_index.v *)

  (* The inductive equality satisfies functional extensionality, and [J] computes on it *)
  Inductive id@{u} (A : Type@{u}) (a : A) : A -> Type@{u} := id_refl : id A a a.

  Definition J@{u v} (A : Type@{u}) (a : A) (P : forall b, id A a b -> Type@{v}) (t : P a (id_refl A a))
    b (e : id A a b) : P b e :=
    match e with id_refl _ _ => t end.

  Definition id_funext (A B : Set) (f g : A -> B) (e : forall x, f x ~ g x) : id (A -> B) f g :=
    cast (id (A -> B) f f) (id (A -> B) f g) (ap (id (A -> B) f) (funext f g e)) (id_refl _ f).

  Lemma J_const A B f g e : J _ f (fun _ _ => nat) 3 g (id_funext A B f g e) ~ 3.
  Proof. exact obseq_refl. Qed.

  Lemma J_const_neg A B f g e : J _ f (fun _ _ => nat) 3 g (id_funext A B f g e) ~ 4.
  Proof. Fail exact obseq_refl. Abort.

  Check fun (A : Type) a (P : forall b, id A a b -> Type) t (e : a ~ a) =>
    eq_refl : J A a P t a (id_refl_cast A a a e) = t.

  (* The branch is casted at fixed universe levels *)
  Lemma J_var (A B : Set) f g e (x : A) :
    J _ f (fun h _ => B) (f x) g (id_funext A B f g e) ~ case_cast B B obseq_refl (f x).
  Proof. exact obseq_refl. Qed.
End Poly.

(** * Modules *)

Module Type Param. Parameter A : Set. Inductive t := tnil | tcons (a : A) (l : t). End Param.
Module F (X : Param). Inductive fl (A : Set) := fnil | fcons (a : A) (l : fl A) (x : X.t). End F.
Declare Module X : Param.
Module FX := F X.

Lemma cast_fcons (A B : Set) (e : FX.fl A ~ FX.fl B) a l t :
  cast _ _ e (FX.fcons _ a l t) ~
  FX.fcons _ (cast _ _ (FX.obseq_fcons_0 _ _ e) a) (cast _ _ (FX.obseq_fcons_1 _ _ e a) l) t.
Proof. exact obseq_refl. Qed.

(* The expected indices may mention the parameters of a functor *)
Module Type Fun. Parameter f : nat -> nat. End Fun.
Module Ap (X : Fun). Inductive ap : nat -> Set := mk n : ap (X.f n). End Ap.
Module Succ. Definition f := S. End Succ.
Module ApS := Ap Succ.
Check fun n (e : S n ~ S n) => eq_refl : ApS.mk_cast (S n) n e = ApS.mk n.
Fail Check fun n (e : n ~ S n) => eq_refl : ApS.mk_cast n n e = ApS.mk n.

(* Implementing a module type compares the rules *)
Module Type Vec. Inductive v (A : Set) : nat -> Set := c (a : A) n (w : v A n) : v A (S n). End Vec.
Module MVec : Vec. Inductive v (A : Set) : nat -> Set := c (a : A) n (w : v A n) : v A (S n). End MVec.
Check fun A a n v e => eq_refl : MVec.c_cast A (S n) a n v e = MVec.c A a n v.

(* The type of the index is Set, whose universe is not a level *)
Module SetIndex.
  Inductive code : Set -> Type := cnat : nat -> code nat | cid (A : Set) (x : code A) : code A.
  Definition decode (A : Set) (c : code A) : A :=
    (fix decode A (c : code A) : A := match c in code A return A with cnat n => n | cid A x => decode A x end) A c.
  Check fun (A B : Set) (e : code A ~ code B) x p =>
    obseq_refl : cast (code A) (code B) e (cid A x) ~ cid_cast B A x p.
  Check fun n => eq_refl : decode nat (cid nat (cnat n)) = n.
End SetIndex.

(** * What is not supported *)

Fail CoInductive stream := sc (n : nat) (s : stream).
Fail Inductive in_prop : Prop := pp.
(* This one is put in Prop *)
Fail Inductive empty_prop :=.
Inductive empty_set : Set :=.
Fail Inductive i5 : nat -> nat -> nat -> nat -> nat -> Set := I5 : i5 0 0 0 0 0.
Fail Inductive sprop_index (A : SProp) : A -> Set := Isp a : sprop_index A a.

(* The type of the index is applied in the rules *)
Module AppliedIndex.
  Set Universe Polymorphism.
  Inductive test@{u v} : forall (x : Type@{u} -> Type@{v}), x nat -> Set := ctest : test (fun _ => nat) 0.
End AppliedIndex.

(* Nothing to generate *)
Inductive in_sprop (A : Type) (a : A) : A -> SProp := spr : in_sprop A a a.

(* Skipped with a warning *)
Section S.
  Variable A : Type.
  Inductive seclist := snil | scons (a : A) (l : seclist).
End S.
Check scons.
Fail Check obseq_scons_0.

Polymorphic Inductive sort_poly@{s; u} (A : Univ@{s ; u}) : Type@{u} := sqc (a : A).
Fail Check obseq_sqc_0.

Unset Observational Inductives.
Inductive unset (A : Type) := unset_mk (a : A).
Fail Check obseq_unset_mk_0.
