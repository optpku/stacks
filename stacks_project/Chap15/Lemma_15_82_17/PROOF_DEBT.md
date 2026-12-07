# API Rationale: Lemma 15.82.17

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.isMPseudoCoherentRelativeTo_iff_boundedAbove_and_homology_finite_ge` | Noetherian bounded criterion separating bounded-above shape from finite homology in the relevant degrees. |
| `CategoryTheory.DerivedCategory.isPseudoCoherentRelativeTo_iff_boundedAbove_and_homology_finite` | Noetherian all-degree finite-homology criterion. |
| `Module.isPseudoCoherentRelativeTo_iff_finite` | Degree-zero module specialization reducing relative pseudo-coherence to canonical module finiteness. |

Noetherian hypotheses remain confined to this recognition leaf; the base relative predicates and
their triangulated operations therefore keep weaker assumptions.
