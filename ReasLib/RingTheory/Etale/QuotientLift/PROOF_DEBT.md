# Proof Debt: Etale Quotient Lifting

`Algebra.Etale.exists_lift_of_quotient` is the canonical owner for the 04D1 existence statement.
It is deliberately an existential proposition: the source asserts existence of a lifted ring and
an identification of its reduction, but does not provide a canonical presentation or a preferred
lift.  Keeping `Nonempty` around the `AlgEquiv` therefore preserves the source's data boundary
without introducing a choice-valued public definition.

The owner lives under `Algebra.Etale` because the input and output conditions are both the
canonical `Algebra.Etale` predicate.  The quotient ideal is written as
`Ideal.map (algebraMap R S) I`, which makes the base-change surface explicit and avoids a
chapter-specific quotient functor wrapper.  `I` and the quotient algebra are ordinary explicit
mathematical inputs; no local instances or notation are needed.

| Proof unit | File | Body | Design reason |
|---|---|---|---|
| `Algebra.Etale.exists_lift_of_quotient` | `ReasLib/RingTheory/Etale/QuotientLift.lean` | `:= sorry` | Reusable quotient-lift existence; preserves the existential ring/algebra/equivalence package and the 04D1 assumptions. |
| `exists_etale_lift_of_quotient` | `stacks_project/Chap10/Lemma_10_143_10.lean` | `:= sorry` | Source-facing bridge retaining the textbook root name and label while downstream code uses the namespaced owner. |
