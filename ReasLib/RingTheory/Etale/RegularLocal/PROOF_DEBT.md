# Etale-local regularity: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Algebra.Etale.localizationAtPrime_isRegularLocalRing_iff` | Owns regular-local ascent and descent at the corresponding source contraction and target prime. |

As in the Noetherian owner, `q : PrimeSpectrum B` is the only point input. The
contraction and both localizations are canonical, so no separate primality or
lies-over evidence is forced on callers. The theorem keeps the two directions
together because etale flatness and the regular closed fiber provide a genuine
equivalence.

## Exact proof-unit manifest

The following theorem body in `ReasLib/RingTheory/Etale/RegularLocal.lean` is
exactly `:= sorry`:

1. `Algebra.Etale.localizationAtPrime_isRegularLocalRing_iff`

The proof will combine Noetherian ascent/descent with flat-local regularity
descent and the regular closed-fiber criterion for ascent.
