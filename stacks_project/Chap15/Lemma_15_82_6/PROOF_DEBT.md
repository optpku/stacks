# API Rationale: Lemma 15.82.6

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IsMPseudoCoherentRelativeTo.obj₃` | Recovers relative `m`-pseudo-coherence of the third vertex of a distinguished triangle. |
| `CategoryTheory.DerivedCategory.IsMPseudoCoherentRelativeTo.obj₂` | Recovers the middle vertex, with the rotation bookkeeping encapsulated by the owner. |
| `CategoryTheory.DerivedCategory.IsMPseudoCoherentRelativeTo.obj₁` | Recovers the first vertex through the same triangulated closure API. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherentRelativeTo.obj₃` | Unbounded pseudo-coherent third-vertex companion. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherentRelativeTo.obj₂` | Unbounded pseudo-coherent middle-vertex companion. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherentRelativeTo.obj₁` | Unbounded pseudo-coherent first-vertex companion. |

Vertex-indexed names keep triangle rotation and shift arguments inside the triangulated owner while
supporting direct dot-notation use from any known pair of vertices.
