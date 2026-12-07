# Remark 15.25.5 API rationale

This entry is a recall and contains no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `PrimeLocalization.DetectsEquality` | Common proposition shared by all five criteria; the finite prime family remains existential. |
| `PrimeLocalization.DetectsEquality.ofIsLocalRing` | Local-ring route. |
| `PrimeLocalization.DetectsEquality.ofIsNoetherianRing` | Noetherian route. |
| `PrimeLocalization.DetectsEquality.ofIsDomain` | Domain route without Noetherianity. |
| `PrimeLocalization.DetectsEquality.ofIsReducedOfFiniteMinimalPrimes` | Reduced/minimal-prime route with set finiteness explicit. |
| `PrimeLocalization.DetectsEquality.ofFiniteWeaklyAssociatedPrimes` | Weakly-associated-prime route, the most direct general detection criterion. |

The criteria are separate theorems rather than instances because multiple
routes may apply and none should trigger selection of a witness family during
typeclass search.
