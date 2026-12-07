# Lemma 15.29.5 API rationale

The main file and `Index.lean` are canonical recall blocks. They add no proof
unit and expose the four clauses as independent APIs.

| Recalled API | Design reason |
| --- | --- |
| `LocalizedModule.Away.Cech.Alternating.Cohomology.isZero_of_gt` | Keeps the family length as the exact cohomological bound. |
| `LocalizedModule.Away.Cech.Alternating.Cohomology.exists_pow_smul_eq_zero` | Preserves the positive-power annihilation statement elementwise. |
| `LocalizedModule.Away.Cech.Alternating.Cohomology.support_subset_zeroLocus` | Gives the geometric support reformulation against `Ideal.span (Set.range f)`. |
| `LocalizedModule.Away.Cech.Alternating.Cohomology.isZero_of_exists_isUnit_span` | Uses invertibility of the induced coefficient-module endomorphism, the source's correct generality. |

`Index.lean` repeats the four owner checks as a compact API index; it does not
define aliases. `UniverseBridges.lean` checks the existing tensor and
base-change isomorphisms directly because no chapter-local `ULift` or universe
transport datum is required. Those checks remain tagged `0G6H` and `0G6I`,
respectively, and create no additional proof debt.

