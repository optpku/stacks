# Etale-local Noetherianity: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Algebra.Etale.localizationAtPrime_isNoetherianRing_iff` | Packages both essential-finite-type ascent and faithfully-flat descent for the canonical local map at one target point. |

The target point is a single `q : PrimeSpectrum B`; its contraction determines
the source localization and carries primality intrinsically, so no separate
ideal or lies-over witness is exposed. `Algebra.Etale A B` remains a stable
property instance of the selected algebra.

## Exact proof-unit manifest

The following theorem body in `ReasLib/RingTheory/Etale/Noetherian.lean` is
exactly `:= sorry`:

1. `Algebra.Etale.localizationAtPrime_isNoetherianRing_iff`

The proof will use essential finite type for ascent along the canonical map
between the prime localizations and faithful flatness for descent.
