# Lemma 15.71.2 integration

| Recalled API | Design reason |
| --- | --- |
| `FactorsThroughProjective.finite` | Uses finiteness of the source to shrink a free factorisation to finitely many coordinates. |
| `projectiveFactors_eq_finiteProjectiveFactors` | Strong submodule equality, so all linear-algebra operations transport at once. |
| `Factorisation.FiniteProjective` | Structured midpoint owner carrying one `Module.FiniteProjective` property and its canonical finite/projective instances. |

The finite source is a canonical typeclass property; the chosen midpoint remains hidden beneath
`Nonempty` unless a structured factorisation is explicitly supplied.
