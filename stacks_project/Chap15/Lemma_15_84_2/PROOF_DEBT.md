# API Rationale: Lemma 15.84.2

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IsPerfectOver.ofIso` | Isomorphism invariance attached to the predicate for direct dot-notation transport. |
| `CategoryTheory.DerivedCategory.perfectOver_isTriangulated` | Packages closure under shifts and cones as the standard triangulated-subcategory interface. |
| `CategoryTheory.DerivedCategory.perfectOver_isStableUnderRetracts` | Retract-closure owner, separate from triangulated closure because saturation is logically additional. |

These three layers express strictly-full, triangulated, and saturated behavior through existing
categorical predicates instead of defining a parallel chapter subcategory.
