# API Rationale: Lemma 15.78.6

| Recalled API | Design reason |
|---|---|
| `isPerfect_and_hasTorAmplitudeIn_of_isPseudoCoherent_of_baseResidueFieldDerivedHomology_vanishing_of_closedFiber_isRegularLocalRing` | Closed-fiber homology formulation of the regular-fiber criterion. |
| `isPerfect_and_hasTorAmplitudeIn_of_isPseudoCoherent_of_restrictScalars_of_closedFiber_isRegularLocalRing` | Restriction-of-scalars Tor-amplitude formulation for callers that already have the base bound. |
| `DerivedCategory.HasTorAmplitudeIn` | Canonical interval predicate used by the second formulation and conclusion. |

The two owner views differ in their natural input data and therefore remain separate.  Both retain the
amplitude bound together with perfectness.
