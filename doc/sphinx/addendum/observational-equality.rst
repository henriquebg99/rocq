:ROCQTOP_ARGS: -allow-rewrite-rules

.. _observational_equality:

Observational equality
======================

.. warning::

   Observational equality is highly experimental. It is built on axioms and on
   :ref:`rewrite rules <rewrite_rules>`, whose consistency, confluence and
   termination are not checked by Rocq.

This section describes the library ``Corelib.Observational.Observational`` and the flag
:flag:`Observational Inductives`, which provide the observational equality
of :cite:`PujetLerayTabareau25`. It is a proof-irrelevant equality, living in :math:`\SProp`,
which satisfies function extensionality and propositional extensionality. Equalities between types
can be used to transport terms with the operator ``cast``, which computes by looking at the types.

Rewrite rules must be enabled by passing ``-allow-rewrite-rules`` to the Rocq program, both to load the
library and to use the flag.

.. rocqtop:: in

   Require Import Corelib.Observational.Observational.

The library
-----------

The observational equality ``a ~ b`` is an inductive type in :math:`\SProp`, with the constructor
``obseq_refl``. The library provides:

- the symbol ``cast``, of type ``forall A B : Type, A ~ B -> A -> B``, and ``cast_prop`` for
  types in :math:`\SProp`;
- the axioms ``funext`` and ``propext``;
- the axioms ``obseq_forall_1`` and ``obseq_forall_2``, which deduce from an equality of two dependent
  products the equality of their domains and of their codomains;
- a rewrite rule which makes casting between two convertible types the identity. The lemma ``cast_refl`` states it,
  and it holds by reflexivity;
- rewrite rules which make ``cast`` compute on dependent products, on ``SProp``, ``Prop`` and ``Set``, and on
  the types ``Empty_set``, ``unit``, ``bool``, ``nat`` and ``comparison``.

.. example::

   .. rocqtop:: all

      Eval cbn in fun (A B : Set) (e : (nat -> A) ~ (nat -> B)) f => cast _ _ e f.
      Eval cbn in fun (A : Set) (e : A ~ A) a => cast _ _ e a.

Observational inductive types
-----------------------------

.. flag:: Observational Inductives

   When this :term:`flag` is on, declaring an inductive type or a record also generates the axioms and the rewrite
   rules which make ``cast`` compute on its constructors. It is off by default, and it requires
   the library ``Corelib.Observational.Observational`` to be loaded.

   For each constructor ``c``, the axioms ``obseq_c_0``, ``obseq_c_1``, … deduce from an equality between
   two instances of the inductive type the equality of the types of each argument of ``c``, let-ins excluded. The rule
   ``rewrite_c`` uses them to cast each argument.

   If the inductive type has no parameters, no indices and no universes, then casting is
   simply the identity.

.. example::

   .. rocqtop:: all

      Set Observational Inductives.
      Inductive list (A : Type) : Type := nil | cons (a : A) (l : list A).
      Check obseq_cons_0.
      Eval cbn in fun (A B : Set) (e : list A ~ list B) a l => cast _ _ e (cons A a l).

When the inductive type has indices, a constructor cannot be cast to other indices, since they might not have the
expected shape. In this case, the following are also generated for each constructor ``c``:

- a symbol ``c_cast``, the *forded* constructor, which takes arbitrary indices
  and proofs that they are equal to those of ``c``. Casts of ``c`` reduce to it;
- a rule ``rewrite_c_cast_refl``, which reduces ``c_cast`` to ``c`` when its indices are convertible to those of ``c``.
  Thus, casting ``c`` to its own type gives back ``c``;
- rewrite rules to cast a forded constructor, and to reduce a :n:`match` on it. The latter
  returns the branch of ``c``, cast to the expected type;
- an axiom ``c_cast_eq``, stating that both constructors are equal once the indices are. It is useful when
  the indices are equal but not convertible.

.. example::

   .. rocqtop:: all

      Inductive vect (A : Type) : nat -> Type :=
      | vnil : vect A 0
      | vcons (a : A) (n : nat) (v : vect A n) : vect A (S n).
      Eval cbn in fun (A : Set) m n (e : vect A (S n) ~ vect A m) a v => cast _ _ e (vcons A a n v).
      Eval cbn in fun (A : Set) n (e : vect A (S n) ~ vect A (S n)) a v => cast _ _ e (vcons A a n v).

.. example::

   In the following, the inductive equality satisfies function extensionality, and pattern-matching on the proof computes.

   .. rocqtop:: all

      Set Universe Polymorphism.
      Inductive id@{u} (A : Type@{u}) (a : A) : A -> Type@{u} := id_refl : id A a a.
      Definition id_funext (A B : Set) (f g : A -> B) (e : forall x, f x ~ g x) : id (A -> B) f g :=
        cast (id (A -> B) f f) (id (A -> B) f g) (ap (id (A -> B) f) (funext f g e)) (id_refl _ f).
      Eval cbn in fun (A B : Set) (f g : A -> B) e =>
        match id_funext A B f g e with id_refl _ _ => 3 end.

Limitations
-----------

- Inductive types in ``Prop`` are rejected. This includes those that Rocq puts in ``Prop`` when their sort
  is not given, such as an inductive type without constructors. Inductive types in :math:`\SProp` are accepted, and nothing is
  generated for them.
- Coinductive types, inductive types with more than 4 indices, and those with an index whose type is in :math:`\SProp` are rejected.
- A rewrite rule cannot bind the universe of the return type of a :n:`match`, thus the rules for :n:`match` cast
  the branches at the fixed universe level of the constant ``case_cast``. More generally, some of the universe constraints that
  the rules need are not checked when they are applied. Those are printed when the rules are declared under
  ``Set Debug "observational"``.

In two more cases, the inductive type is declared but nothing is generated for it:

.. warn:: Rewrite rules cannot be declared in sections, hence the computation rules of the observational cast are not generated for this inductive type.
   :name: observational-in-section
   :undocumented:

.. warn:: Observational inductives do not support sort polymorphism yet, hence the computation rules of the observational cast are not generated for this inductive type.
   :name: observational-sort-polymorphism
   :undocumented:
