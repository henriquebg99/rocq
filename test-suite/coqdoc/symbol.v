(* -*- mode: coq; coq-prog-args: ("-allow-rewrite-rules") -*- *)
(** Symbols and rewrite rules *)

Symbol pplus : nat -> nat -> nat.

Rewrite Rules pplus_rules :=
| pplus ?n 0 => ?n
| pplus ?n (S ?m) => S (pplus ?n ?m).

Definition double n := pplus n n.
