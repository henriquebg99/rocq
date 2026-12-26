(* -*- mode: coq; coq-prog-args: ("-allow-rewrite-rules") -*- *)

(* The replacement of a rule goes through another rule, which captures a term under a binder:
   [resubst_union] in cClosure.ml raised an assertion failure *)
Symbol f g : (nat -> nat) -> nat.
Rewrite Rule f_rule := f (fun x => S ?b) => g (fun y => S ?b@{x:=y}).
Rewrite Rule g_rule := g (fun x => S ?b) => ?b@{x:=0}.

Goal f (fun x => S (x + 1)) = 1.
Proof. lazy. match goal with |- 1 = 1 => idtac end. reflexivity. Qed.
Check eq_refl : f (fun x => S (x + 1)) = 1.

(* With variables of the context and several binders *)
Symbol f2 g2 : (nat -> nat -> nat) -> nat -> nat.
Rewrite Rule f2_rule := f2 (fun x y => S ?b) ?c => g2 (fun u v => S (?b@{x:=v; y:=u} + ?c)) ?c.
Rewrite Rule g2_rule := g2 (fun x y => S ?b) ?c => ?b@{x:=?c; y:=1}.

Goal forall a z, (fun k => f2 (fun x y => S (x + (y + k))) a) z = 1 + (a + z) + a.
Proof. intros. lazy. match goal with |- ?a = ?a => idtac end. reflexivity. Qed.
Check fun a z => eq_refl : (fun k => f2 (fun x y => S (x + (y + k))) a) z = 1 + (a + z) + a.
Fail Check fun a z => eq_refl : (fun k => f2 (fun x y => S (x + (y + k))) a) z = a + (1 + z) + a.
