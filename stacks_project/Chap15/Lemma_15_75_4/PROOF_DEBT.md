# API Rationale: Lemma 15.75.4

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.IsPerfect.obj₃` | Third-vertex two-out-of-three view, matching the first source orientation. |
| `DerivedCategory.IsPerfect.obj₂` | Second-vertex two-out-of-three view, avoiding a manual rotation of the triangle. |
| `DerivedCategory.IsPerfect.obj₁` | First-vertex two-out-of-three view, completing the symmetric API. |
| `DerivedCategory.IsPerfect.isTriangulated` | Packages the three closure properties as the reusable triangulated predicate. |
| `DerivedCategory.IsPerfect.shift` | Supplies stability under shifts used by the triangle formulations. |
| `CochainComplex.IsBoundedFiniteProjective.shift` | Tracks the corresponding bounded finite-projective model operation before passage to the derived category. |
| `CochainComplex.IsBoundedFiniteProjective.mappingCone` | Provides the model-side closure operation underlying the third-vertex case. |

The three typed checks preserve source-facing orientations while the owner keeps the common
triangulated closure theorem canonical.
