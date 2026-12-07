# Etale local Krull dimension: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Algebra.Etale.ringKrullDim_localizationAtPrime_eq` | Packages the faithfully-flat lower bound and quasi-finite upper bound as the equality used by dimension computations. |

This owner retains `(q : Ideal B) [q.IsPrime]`, matching the existing
Krull-dimension and localization comparison APIs as well as the Chapter 10
recall. The Noetherian property is not required. `Algebra.Etale A B` is a
canonical algebra property and therefore remains an instance.

The declaration is tagged `07QP`, the source label for this etale-local
dimension equality; the former `02GH` tag described a different owner context.

## Exact proof-unit manifest

The declaration `Algebra.Etale.ringKrullDim_localizationAtPrime_eq` in
`ReasLib/RingTheory/KrullDimension/Etale.lean` has body exactly `:= sorry`.
