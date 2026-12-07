# Row-partitioned adjugate proof debt

This leaf owns the reusable matrix identities behind Stacks Tag `080R`.
The API is deliberately independent of modules, presentations, and numbered
chapter files.

| Declaration | Proof route | API design reason |
| --- | --- | --- |
| `Matrix.vecMul_adjugate_apply` | Rewrite `v vecMul A.adjugate` as `A.transpose.adjugate mulVec v`, use `Matrix.cramer_eq_adjugate_mulVec`, then `Matrix.cramer_transpose_apply`. | This is the entrywise Cramer invariant.  It removes the artificial `Fin m` and block-matrix packaging from every downstream row-replacement argument. |
| `Matrix.toRows₂_mul_adjugate_apply` | Rewrite the matrix-product entry as `Matrix.vecMul (A.toRows₂ i) A.toRows₁.adjugate j`, then apply `Matrix.vecMul_adjugate_apply`. | This exact-shape companion is the canonical lower-block view of the primitive.  It lets row-partition consumers avoid restating the matrix-entry/row-vector conversion. |
| `Matrix.fromRows_mul_adjugate` | Apply `Matrix.fromRows_mul`, then rewrite the square top block with `Matrix.mul_adjugate`. | This is the structural row-partition identity.  Naming it avoids repeated local glue while keeping the arbitrary lower row type `κ` free of typeclass assumptions. |
| `Matrix.mul_toRows₁_adjugate` | Apply `Matrix.fromRows_mul_adjugate` to `A.toRows₁` and `A.toRows₂`, then simplify with `Matrix.fromRows_toRows`. | This exact-shape companion is the canonical whole-matrix `toRows` view.  It removes reconstruction rewrites from source specializations and downstream column arguments. |
| `lowerBlock_mul_adjugate_apply` | Specialize `Matrix.toRows₂_mul_adjugate_apply` to `ι = Fin m` and `κ = Fin l`. | This keeps the former chapter name and the maximal-minor reading of the source while directing reusable code to the generalized exact-shape companion. |
| `mul_adjugate_top_block_eq_fromRows` | Specialize `Matrix.mul_toRows₁_adjugate` to `ι = Fin m` and `κ = Fin l`. | This remains the label-bearing source statement for semantic fidelity; deprecation directs downstream code to the generalized owner. |

## Proof-unit manifest

| Fully qualified declaration | File | Role |
| --- | --- | --- |
| `Matrix.vecMul_adjugate_apply` | `ReasLib/LinearAlgebra/Matrix/Adjugate/RowPartition.lean` | Entrywise reusable primitive. |
| `Matrix.toRows₂_mul_adjugate_apply` | `ReasLib/LinearAlgebra/Matrix/Adjugate/RowPartition.lean` | Exact-shape lower-block convenience theorem. |
| `Matrix.fromRows_mul_adjugate` | `ReasLib/LinearAlgebra/Matrix/Adjugate/RowPartition.lean` | Structural reusable primitive. |
| `Matrix.mul_toRows₁_adjugate` | `ReasLib/LinearAlgebra/Matrix/Adjugate/RowPartition.lean` | Exact-shape whole-matrix convenience theorem. |
| `lowerBlock_mul_adjugate_apply` | `stacks_project/Chap10/Lemma_10_15_6.lean` | Deprecated `Fin`-indexed source bridge. |
| `mul_adjugate_top_block_eq_fromRows` | `stacks_project/Chap10/Lemma_10_15_6.lean` | Deprecated `Fin`-indexed source bridge. |

The hypotheses are minimal for the imported adjugate API: `CommRing R`,
`Fintype ι`, and `DecidableEq ι`.  The latter is required by
`Matrix.adjugate` and `Matrix.updateRow`; it is an instance parameter rather
than explicit data.  No notation or global instance is introduced. The two
convenience views are intentionally not simp lemmas: expanding an adjugate
product into row blocks should remain an explicit proof step.
