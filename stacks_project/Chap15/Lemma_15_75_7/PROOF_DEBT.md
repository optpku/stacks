# API Rationale: Lemma 15.75.7

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.IsPerfect.of_bounded_of_homology` | Converts perfect cohomology of the canonical bounded object into perfectness without rebuilding the bounded-derived embedding. |
| `ModuleCat.IsPerfect` | Keeps the coefficient-module perfect predicate visible at the endpoint of the source statement. |

The bounded object and its homology functor remain canonical owner data; this file only records the
source orientation.
