(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** Computation rules of the observational [cast] on inductive types, for the option
    [Observational Inductives]. *)

val declare_inductive_observational_data : ?loc:Loc.t -> Names.inductive -> unit
(** Given an inductive type that was just declared, declares, for each of its constructors [c]:
    - one axiom [obseq_<c>_<n>] per argument, which deduces the equality of the types of the
      [n]-th argument from the equality of two instances of the inductive type,
    - the rewrite rule that propagates [cast] through [c].

    When the inductive type has indices, [c] is first replaced by its forded version [<c>_cast],
    which returns the inductive type at any index and takes equality proofs in exchange.
    This is a symbol, with rewrite rules for [cast] and for pattern matching. *)

val declare_equivalence_cast_rule :
  ?loc:Loc.t -> name:Names.Id.t -> Names.inductive -> Names.inductive -> Constr.t -> unit
(** [declare_equivalence_cast_rule ~name indA indB fwd] declares the rewrite
    rule [cast A B _ ?t ==> fwd ?t] between two inductives. *)
