# API Rationale: Lemma 15.92.12

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.DerivedCompletion.isZero_of_isIso_smul` | Invertible action by an element of the ideal is the sharp map-level reason completion vanishes. |
| `DerivedCategory.DerivedCompletion.isZero_of_mem_localizationAway_essImage` | Essential-image membership is the categorical localization view used by restriction arguments, avoiding a manually supplied action isomorphism. |

The two theorems expose the same phenomenon at algebraic and categorical surfaces. Both conclude
`IsZero`, the invariant derived-category formulation, and neither introduces a chosen zero
isomorphism as public data.
