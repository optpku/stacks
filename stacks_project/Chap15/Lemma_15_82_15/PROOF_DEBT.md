# API Rationale: Lemma 15.82.15

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.isMPseudoCoherentRelativeTo_iff_of_intermediate_isPseudoCoherentRelativeTo` | Compares bounded relative pseudo-coherence across an intermediate pseudo-coherent base. |
| `CategoryTheory.DerivedCategory.isPseudoCoherentRelativeTo_iff_of_intermediate_isPseudoCoherentRelativeTo` | Unbounded intermediate-base comparison. |

The iff statements expose preservation and reflection in one interface and keep the intermediate
ring as an ordinary explicit parameter rather than hidden tower data.
