# API Rationale: Lemma 15.107.2

| Recalled API | Design reason |
|---|---|
| `Unibranch.Henselization.normalizationBaseChange` | The tensor base change of the normalization is canonical concrete ring data used by both prime maps. |
| `Unibranch.Henselization.normalizationMap` | The left structural map is exposed separately for maximal-spectrum calculations. |
| `Unibranch.Henselization.henselizationMap` | The right structural map controls contraction of minimal primes to the Henselization. |
| `Unibranch.Henselization.maximalIdeals_bijOn` | Bijectivity on maximal ideals is attached to the normalization map without selecting an inverse function. |
| `Unibranch.Henselization.minimalPrimes_bijOn` | The companion property records bijectivity on minimal primes for the other structural map. |
| `Unibranch.Henselization.minimalPrime_existsUnique_maximalIdeal` | The incidence theorem gives the unique maximal ideal over each minimal prime. |
| `Unibranch.Henselization.maximalIdeal_existsUnique_minimalPrime` | The reverse incidence statement is independently useful and avoids manually inverting the preceding bijections. |

The base-changed ring and its two maps are concrete owner data; bijectivity and uniqueness remain
Prop-valued facts.  Separate directional incidence theorems keep downstream proofs free of arbitrary
inverse choices.
