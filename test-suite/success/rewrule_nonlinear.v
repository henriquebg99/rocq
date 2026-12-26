(* -*- mode: coq; coq-prog-args: ("-allow-rewrite-rules") -*- *)

(* Pattern variables that occur several times: the matched terms must be convertible *)

Symbol eqb : forall A : Type, A -> A -> bool.
Rewrite Rule eqb_refl := eqb _ ?x ?x => true.

Check eq_refl : eqb nat (1 + 1) 2 = true.
Fail Check eq_refl : eqb nat 1 2 = true.
Check fun x : nat => eq_refl : eqb nat (0 + x) x = true.
Fail Check fun x y : nat => eq_refl : eqb nat x y = true.

(* Reduction of closed terms *)
Goal eqb nat (1 + 1) 2 = true.
Proof.
  assert_succeeds (lazy; match goal with |- true = true => idtac end).
  assert_succeeds (cbv; match goal with |- true = true => idtac end).
  assert_succeeds (cbn; match goal with |- true = true => idtac end).
  assert_succeeds (simpl; match goal with |- true = true => idtac end).
  reflexivity.
Qed.

(* [cbv] must know the variables of the binders that it crosses *)
Parameter Q : nat -> Set.
Inductive L : Set := mkL : forall x : nat, let y := S x in Q y -> L.
CoInductive St : Set := SC : bool -> St -> St.

Goal (fun x y : nat => (eqb _ x x, eqb _ x y)) = (fun x y => (true, eqb _ x y)).
Proof. cbv. match goal with |- ?a = ?a => idtac end. reflexivity. Qed.

Goal (forall x y : nat, eqb _ x x = eqb _ x y) = (forall x y : nat, true = eqb _ x y).
Proof. cbv. match goal with |- ?a = ?a => idtac end. reflexivity. Qed.

Goal (fun (z : nat) (l : L) => match l with mkL x y a => (eqb _ y (S x), eqb _ y z) end)
   = (fun (z : nat) (l : L) => match l with mkL x y a => (true, eqb _ (S x) z) end).
Proof. cbv. match goal with |- ?a = ?a => idtac end. reflexivity. Qed.

Goal (fun y => fix f (n : nat) : bool -> bool :=
        match n with 0 => fun b => eqb _ y y | S k => fun b => f k (eqb _ k y) end)
   = (fun y => fix f (n : nat) : bool -> bool :=
        match n with 0 => fun b => true | S k => fun b => f k (eqb _ k y) end).
Proof. cbv. match goal with |- ?a = ?a => idtac end. reflexivity. Qed.

Goal (fun y => cofix s (x : nat) : St := SC (eqb _ x x) (SC (eqb _ x y) (s x)))
   = (fun y => cofix s (x : nat) : St := SC true (SC (eqb _ x y) (s x))).
Proof. cbv. match goal with |- ?a = ?a => idtac end. reflexivity. Qed.

(* The terms are compared while matching goes under the binders of another pattern *)
Symbol P : SProp.
Parameter F : P -> nat.
Inductive C : Set := c0 | c1 (a : nat) (b := S a) (c d : nat).
Symbol c : nat -> C.
Symbol all : (nat -> P -> P -> bool) -> bool.
Rewrite Rule all_true := all (fun x p q => true) => true.
Rewrite Rule all_match :=
  all (fun x p q => match c ?n with c0 => true | c1 a b c d => true end) => true.
Symbol ty : Set -> bool.
Symbol El : bool -> Set.
Rewrite Rule El_true := El true => bool.
Rewrite Rule ty_forall := ty (forall (x : nat) (p q : P), bool) => true.

Ltac all_reductions :=
  assert_succeeds (lazy; match goal with |- ?a = ?a => idtac end);
  assert_succeeds (cbv; match goal with |- ?a = ?a => idtac end);
  assert_succeeds (cbn; match goal with |- ?a = ?a => idtac end).

Goal forall z, all (fun x p q => eqb _ (F p + x + (0 + z)) (F q + x + z)) = true.
Proof. intros. all_reductions. reflexivity. Qed.

Goal forall z, all (fun x p q => match c z with
  | c0 => eqb _ (F p + x) (F q + (0 + x))
  | c1 a b c d => eqb _ (b + d + z) (S (a + d + (0 + z))) end) = true.
Proof. intros. all_reductions. reflexivity. Qed.

Goal forall z, all (fun x p q => match c z with
  | c0 => true
  | c1 a b c d => eqb _ (b + d + z) (S (a + c + z)) end) = true.
Proof. intros. Fail reflexivity. Abort.

Goal forall z, ty (forall x p q, El (eqb _ (F p + z + x) (F q + (0 + z) + x))) = true.
Proof. intros. all_reductions. reflexivity. Qed.

(* [lazy] when the compared terms are irrelevant and shared, or mention variables bound by a crossed binder *)
Symbol K : forall A B : Set, A -> B.
Rewrite Rule K_refl := K ?A ?A ?x => ?x.
Goal forall (f : P -> Set) (p q : P) (a : f p), (fun X (a : X) => (K X (f q) a, X)) (f p) a = (@pair (f q) Set a (f p)).
Proof. intros. lazy. match goal with |- ?a = ?a => idtac end. reflexivity. Qed.
Goal forall (A : Set) (B := A) (F : Set -> Set), nat ->
  (fun (C : Set) (x : F B) (z : F C) => (K (F B) (F A) x, K (F C) (F B) z))
  = (fun (C : Set) (x : F B) (z : F C) => (x, K (F C) (F B) z)).
Proof. intros. lazy. match goal with |- ?a = ?a => idtac end. reflexivity. Qed.

(* Repeated variables under binders are not supported *)
Symbol h : (nat -> nat) -> (nat -> nat) -> bool.
Fail Rewrite Rule h_refl := h (fun x => S ?f) (fun x => S ?f) => true. (* Variable ?f is bound multiple times in the pattern, which is only supported outside of binders. *)
