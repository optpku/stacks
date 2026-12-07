# Scalar left inverses and maximal-minor ideals

## API decisions

| API | Design reason |
|---|---|
| `Matrix.MinorIdeal.exists_mul_eq_smul_one` | The row index is an arbitrary finite type `ι`; the textbook's `Fin n` coordinates are presentation data, not part of the determinant criterion.  The namespace makes the otherwise generic name discoverable beside `minorIdeal`. |
| `Matrix.MinorIdeal.pow_mem_of_mul_eq_smul_one` | The explicit witness matrix is the atomic input needed by later determinant arguments, so this form is independent of existential elimination. |
| `Matrix.MinorIdeal.pow_mem_of_exists_mul_eq_smul_one` | This is the convenient Prop-level bridge for callers that only retain existence of a scalar left inverse. |

Only the square column index `Fin m` is retained: its cardinality is the
exponent and the minor size in the conclusion.  No `m ≤ Fintype.card ι`
hypothesis is imposed; the maximal-minor API already handles the degenerate
range.  No local instance, notation, or chapter dependency is introduced.

## Proof-unit manifest

Every remaining `:= sorry` is Prop-valued and is scheduled independently:

| Proof unit | File |
|---|---|
| `Matrix.MinorIdeal.exists_mul_eq_smul_one` | `ReasLib/LinearAlgebra/Matrix/MinorIdeal/LeftInverse.lean` |
| `Matrix.MinorIdeal.pow_mem_of_mul_eq_smul_one` | `ReasLib/LinearAlgebra/Matrix/MinorIdeal/LeftInverse.lean` |
| `Matrix.MinorIdeal.pow_mem_of_exists_mul_eq_smul_one` | `ReasLib/LinearAlgebra/Matrix/MinorIdeal/LeftInverse.lean` |
| `exists_mul_eq_smul_one_of_mem_minorIdeal` | `stacks_project/Chap10/Lemma_10_15_5.lean` |
| `pow_mem_minorIdeal_of_mul_eq_smul_one` | `stacks_project/Chap10/Lemma_10_15_5.lean` |
| `pow_mem_minorIdeal_of_exists_mul_eq_smul_one` | `stacks_project/Chap10/Lemma_10_15_5.lean` |

The three chapter declarations are the source-faithful `Fin n`
specializations and compatibility names.  New downstream code should import
the ReasLib leaf and use the namespace-qualified declarations.

## Deliberately non-public source helpers

The former chapter file also exposed adjugate projection, maximal-minor
witness construction, square-matrix extension, and characteristic-polynomial
calculations.  Repository search found no consumer for those names.  They
depend on the selected `Fin` row presentation and exist only to prove the
three statements above, so they are classified as `remove_from_public_surface`
(or `keep_item_local` if a future proof implementation needs them).  The
canonical reusable content is exactly the three `Matrix.MinorIdeal` statements
listed above; retaining the old calculation helpers would create a second,
chapter-shaped determinant API.
