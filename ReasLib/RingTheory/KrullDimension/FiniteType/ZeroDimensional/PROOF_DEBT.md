# Proof debt: zero-dimensional finite-type algebras

The equivalence list is retained as the source-facing entry, while its common
iff criteria and cardinality consequences are separate, fully proved
owner-level propositions. This keeps later code from destructuring a large
`List.TFAE` when it needs only one direction.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `Algebra.FiniteType.zeroDimensionalTFAE` | Textbook package of the seven equivalent zero-dimensional criteria, preserving source order and all listed predicates. | Complete |
| `Algebra.FiniteType.finiteMaximalSpectrum_iff_krullDimLE_zero` | Canonical finite-maximal-spectrum criterion for order-theoretic callers; avoids requiring users to navigate the TFAE list. | Complete |
| `Algebra.FiniteType.infiniteMaximalSpectrum_iff_not_krullDimLE_zero` | Negative/instance-friendly companion, useful when proving existence of nonclosed points. | Complete |
| `Algebra.FiniteType.infiniteMaximalSpectrum_of_pos_ringKrullDim` | Direct positive-dimension corollary; no redundant `Nontrivial S` assumption because the strict inequality supplies it. | Complete |
| `Algebra.FiniteType.exists_nonZeroDivisor_nonunit_of_pos_ringKrullDim` | Regular-element consequence for later principal-quotient arguments, kept separate from the spectrum cardinality API. | `:= sorry` |

`Field k`, finite type, and `CommRing S` are retained as the source's
finite-type-over-a-field context; no stronger regularity or noetherian class
is silently added.

## Proof-unit manifest

The only remaining proof unit is
`Algebra.FiniteType.exists_nonZeroDivisor_nonunit_of_pos_ringKrullDim` in
`ReasLib/RingTheory/KrullDimension/FiniteType/ZeroDimensional.lean`.
