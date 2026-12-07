# Lemma 15.65.14 integration

This facade recalls finite principal-open descent and its lower-level span criteria. It chooses no
cover beyond the explicit input and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `IsMPseudoCoherent.of_localizationAway_unitIdeal f hunit hloc` | The full-type source check keeps the finite family, unit-ideal proof, cutoff, and localization orientation explicit. |
| `IsPseudoCoherent.of_localizationAway_unitIdeal f hunit hloc` | The all-cutoff source clause is checked separately because it consumes pseudo-coherence at every member of the same cover. |
| `DerivedCategory.IsMPseudoCoherent.iff_localizationAway_unitIdeal` | The fixed-cutoff two-way criterion packages both preservation and descent for a chosen finite principal-open cover. |
| `DerivedCategory.IsPseudoCoherent.iff_localizationAway_unitIdeal` | The pseudo-coherent equivalence lifts the criterion across all cutoffs without duplicating cover bookkeeping. |
| `DerivedCategory.IsMPseudoCoherent.of_localizationSpan` | This lower-level set-indexed core supports consumers whose localizations are given by a spanning set rather than a finite family. |
| `DerivedCategory.IsPseudoCoherent.of_localizationSpan` | The matching all-cutoff span theorem prevents finite-family notation from becoming a restriction of the reusable owner. |
