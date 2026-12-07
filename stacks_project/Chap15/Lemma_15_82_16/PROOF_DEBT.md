# API Rationale: Lemma 15.82.16

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IsMPseudoCoherentRelativeTo.localizationAway_unitIdeal_iff` | Finite principal-open descent criterion for bounded relative pseudo-coherence. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherentRelativeTo.localizationAway_unitIdeal_iff` | Unbounded principal-cover descent companion. |

The finite family and unit-ideal witness stay explicit.  The iff form supports both restriction and
gluing without installing family-indexed localization instances.
