# API Rationale: Lemma 15.91.6

| Recalled API | Design reason |
|---|---|
| `beauvilleLaszloCechLeftMap` | This is the concrete diagonal/base-change map and is public because later exactness statements refer to its injectivity. |
| `beauvilleLaszloCechRightMap` | This is the concrete difference map to the overlap and is public because its range controls middle and right exactness. |
| `beauvilleLaszloCechSequence` | Packaging the maps as a `ShortComplex` exposes standard exactness operations while retaining the literal Cech differential. |
| `beauvilleLaszloCechRightMap_surjective_of_principalPowerQuotientMapBijective` | Positive-power quotient compatibility is precisely the noncanonical evidence needed for right surjectivity. |
| `beauvilleLaszloCechLeftMap_injective_iff_fPowerTorsionToExtension_injective` | The iff records the exact obstruction to left exactness, avoiding a stronger torsion-free assumption. |
| `beauvilleLaszloCechMiddle_exact_iff_fPowerTorsionToExtension_surjective` | The iff isolates the independent obstruction to middle exactness as surjectivity on power torsion. |
| `isBeauvilleLaszloGlueingPairAlong_iff_bijective_fPowerTorsionToExtension` | Combining the two obstruction statements is the reusable ring-level glueing-pair criterion. |
| `principalAdicCompletion_isBeauvilleLaszloGlueingPairAlong_iff_bijective_fPowerTorsion` | The completion specialization removes the canonical quotient-comparison bookkeeping while preserving the sharp torsion criterion. |

The API deliberately keeps maps, the packaged complex, fine-grained exactness criteria, and the
combined predicate as separate layers. This lets downstream code use only the amount of structure
it needs and avoids baking Noetherian or regularity assumptions into the generic owner.
