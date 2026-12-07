# API Rationale: Lemma 15.92.21

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.DerivedCompletion.map_isIso_ge_one_and_epi_zero` | This map-level theorem records the sharp upper cohomological behavior: isomorphisms above zero and an epimorphism at the boundary. |
| `DerivedCategory.DerivedCompletion.map_isIso_le_neg_succ_and_mono_neg` | The lower bound explicitly includes the number of ideal generators, exposing the precise cohomological shift and monomorphism boundary. |

The API speaks about the canonical completion map rather than only comparing abstract cohomology
objects. Boundary mono/epi statements are kept alongside the isomorphism ranges because they carry
strictly more information and are needed by spectral-sequence arguments.
