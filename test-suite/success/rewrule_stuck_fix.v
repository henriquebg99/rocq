(* -*- mode: coq; coq-prog-args: ("-allow-rewrite-rules") -*- *)

(* An argument that does not match because it is a stuck fixpoint can still be used by the next
   rules: it used to stay locked, and conversion raised an anomaly. *)

Symbol f : nat -> nat.
Rewrite Rules f_red :=
| f O => O
| f ?x => ?x.

Goal forall n, f (n + 0) = n + (fun x => x) 0.
Proof. intros. reflexivity. Qed.

Symbol g : nat -> nat.
Rewrite Rule g_S := g (S ?x) => ?x.
Rewrite Rule g_id := g ?x => ?x.

Goal forall n, g (n + 0) = n + (fun x => x) 0.
Proof. intros. reflexivity. Qed.
