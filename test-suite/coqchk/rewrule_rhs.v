(* -*- mode: coq; coq-prog-args: ("-allow-rewrite-rules") -*- *)

(* Bound variables applied in a right-hand side: rocqchk failed with "index out of bounds" *)
Symbol h : nat -> nat.
Rewrite Rule h_rule := h ?a => (fun k : nat -> nat => k ?a) S.

(* Pattern variables below an applied bound variable *)
Symbol f : (nat -> nat) -> (nat -> nat) -> nat.
Rewrite Rule f_rule := f (fun x => S ?b) => fun k => k (k ?b@{x:=k 0}).
