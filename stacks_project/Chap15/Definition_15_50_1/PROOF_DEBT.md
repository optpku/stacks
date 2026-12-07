# Definition 15.50.1 integration

This chapter file is a recall facade and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `IsGRing` | The reusable owner is a canonical ring property extending `IsNoetherianRing`; the chapter does not duplicate the class. |
| `PrimeSpectrum.CompletedLocalRing` | Completed local rings are indexed by primes independently of G-rings, so this type stays in the prime-spectrum completion owner. |
| `PrimeSpectrum.completedLocalMap` | The named map prevents consumers from reconstructing the localization-to-completion morphism and its algebra instances. |
| `isGRing_iff_forall_regular_localization_completion` | The criterion is the explicit constructor/eliminator view of the class and is the statement closest to the textbook definition. |

