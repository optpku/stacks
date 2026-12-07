# API Rationale: Lemma 15.75.14

| Recalled API | Design reason |
|---|---|
| `ModuleCat.isPerfect_iff_finite` | Regular-ring module specialization identifying perfect modules with finite modules. |
| `DerivedCategory.isPerfect_iff_bounded_and_finite_homology` | Derived-category view that exposes boundedness and finite homology independently of a selected representative. |

The source keeps both module and derived formulations because they serve different downstream
interfaces; neither is re-proved in the chapter.
