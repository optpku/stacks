# API Rationale: Lemma 15.112.5

| Recalled API | Design reason |
|---|---|
| `formally_smooth_for_maximalIdeal_adic_iff_weakly_unramified_and_separable_residueField` | The source equivalence decomposes adic formal smoothness into ramification index one and separable residue extension. |
| `IsExtensionOfDiscreteValuationRings.WeaklyUnramified` | The ramification predicate is a canonical DVR-extension property. |
| `RingHom.formally_smooth_for_adic` | The generic map-level adic smoothness predicate is reused rather than defining a DVR-specific variant. |

The equivalence connects existing owners; neither side is redefined in the chapter.  The maximal ideal
and residue map are canonical for local DVR extensions, so no auxiliary topology or field embedding is
selected.
