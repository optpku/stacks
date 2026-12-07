# API Rationale: Example 15.94.5

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.PrincipalCompletion.ofModule` | The principal derived completion of a module is named concrete derived-category data. |
| `CategoryTheory.DerivedCategory.PrincipalCompletion.moduleHomology` | A dedicated homology view keeps degree bookkeeping consistent across all computations. |
| `CategoryTheory.DerivedCategory.PrincipalCompletion.moduleHomologyNegOne_isIsomorphic_tateModule` | Degree `-1` is identified with the Tate module as an isomorphism property of the canonical objects. |
| `CategoryTheory.DerivedCategory.PrincipalCompletion.moduleHomologyZero_shortExact` | The degree-zero result is naturally a short exact sequence, retaining both kernel and cokernel information. |
| `CategoryTheory.DerivedCategory.PrincipalCompletion.moduleHomology_isZero_of_ne_zero_or_negOne` | All remaining degrees vanish; a single theorem with the sharp degree condition avoids a family of aliases. |
| `CategoryTheory.DerivedCategory.PrincipalCompletion.cohomology_shortExact` | The complex-level version generalizes the module computation and exposes its canonical exact sequence. |

The owner separates completion and homology data from isomorphism, exactness, and vanishing
properties. The module APIs are computational specializations; the final complex theorem is the
reusable derived-category layer.
