# API Rationale: Lemma 15.92.6

| Recalled API | Design reason |
|---|---|
| `ModuleCat.DerivedComplete.isWeakSerreClass` | Closure under kernels, cokernels, and extensions is canonical structure on the full module subcategory, so it is exposed as the standard weak-Serre instance. |
| `DerivedCategory.DerivedComplete.property_eq_cohomologyIn` | Equality of object properties records that the derived full subcategory is defined exactly by derived-complete cohomology, not merely implied by it. |
| `DerivedCategory.DerivedComplete.mem_iff` | The membership iff is the ergonomic element-level view used by downstream subcategory proofs. |

The weak-Serre fact is an instance because it is canonical for the selected ideal; the cohomology
comparison remains an explicit theorem. The owner keeps module and derived-category layers separate
while proving they describe the same full subcategory.
