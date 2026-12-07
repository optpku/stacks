# Etale quotient-section decompositions: API design and proof debt

All three declarations are proposition-valued existence theorems. They expose the decompositions
needed by tags `0EM1`, `0EM3`, and `0EM4` without choosing global idempotents or algebra
equivalences.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Algebra.Etale.exists_quotientProductEquiv_of_section` | 5/5 | The etale structure is the stable owner of the quotient splitting. The ideal and section are explicit because they select the closed fiber and retraction. The first-coordinate equation is retained so callers do not reconstruct compatibility with the base algebra map. | `:= sorry` |
| `Algebra.Etale.exists_integralClosureQuotientEquiv_of_section` | 4/5 | This intermediate API exposes only the quotient factor identified with `A / I`. It is separate from the full product theorem because arguments may need the base factor but not a chosen complementary equivalence. | `:= sorry` |
| `Ideal.HasIntegralAlgebraIdempotentLifting.exists_integralClosureProductEquiv_of_etaleSection` | 5/5 | The full decomposition is controlled by the selected ideal's integral-algebra idempotent-lifting property, so the theorem belongs to that predicate namespace. The proof is explicit rather than an instance, allowing use through any henselian-pair criterion without adding a search path. | `:= sorry` |

`Algebra.Etale A A'` remains an instance input because it is canonical structure on the algebra.
The quotient factors use Mathlib's existing `Ideal.Quotient` presentation; no parallel quotient
type is introduced. The local notations in the implementation scope abbreviate repeated canonical
quotient types only and do not enter the exported declarations. The larger target universe in the
0EM4 theorem is inherited exactly from `Ideal.HasIntegralAlgebraIdempotentLifting.{u, v}` rather
than strengthened to a same-universe assumption.

## Exact proof-unit manifest

All declarations are in `ReasLib/RingTheory/Etale/QuotientSection.lean` with bodies exactly
`:= sorry`.

1. `Algebra.Etale.exists_quotientProductEquiv_of_section` -- descend the section to the quotient,
   identify its kernel with an idempotent-generated ideal, and split by that idempotent.
2. `Algebra.Etale.exists_integralClosureQuotientEquiv_of_section` -- transport the first quotient
   factor through the integral-closure comparison.
3. `Ideal.HasIntegralAlgebraIdempotentLifting.exists_integralClosureProductEquiv_of_etaleSection`
   -- lift the quotient idempotent and form the two complementary quotient factors.
