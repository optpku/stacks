# API Rationale: Lemma 15.82.5

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.isMPseudoCoherentRelativeTo_iff_restrictScalars_of_finite` | Finite scalar-restriction equivalence for bounded relative pseudo-coherence. |
| `CategoryTheory.DerivedCategory.isPseudoCoherentRelativeTo_iff_restrictScalars_of_finite` | Unbounded companion using the same finite change-of-base boundary. |

Both APIs are iff statements because finite restriction both preserves and reflects the property;
the finiteness hypothesis remains explicit at the ring-map boundary.
