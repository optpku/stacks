# Koszul change of basis: API design and proof debt

This leaf owns the explicit forward and inverse Koszul maps induced by an
invertible matrix and packages them as an isomorphism only after stating both
inverse laws.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `KoszulComplex.linearForm_matrixTranspose` | Records the transpose convention for applying a matrix to a coefficient family. | `:= sorry`. |
| `KoszulComplex.linearForm_matrixTranspose_comp_inv` | Gives the compatibility equation needed by the forward Koszul map, using the inverse transpose. | `:= sorry`. |
| `KoszulComplex.matrixLinearCombinationHom` | Defines the forward map explicitly through the inverse-transpose exterior-power map. | Explicit data with a compatibility proof. |
| `KoszulComplex.matrixLinearCombinationInv` | Defines the reverse map explicitly through the transpose map. | Explicit data with a compatibility proof. |
| `KoszulComplex.matrixLinearCombinationHom_inv_id` | States the forward-then-reverse identity. | `:= sorry`. |
| `KoszulComplex.matrixLinearCombinationInv_hom_id` | States the reverse-then-forward identity. | `:= sorry`. |
| `KoszulComplex.matrixLinearCombinationIso` | Packages the two already-explicit maps and their Prop inverse laws; it does not obtain an inverse by choice. | Explicit isomorphism data. |
| `KoszulComplex.matrixLinearCombinationIso_hom_f` | Exposes the forward component as the inverse-transpose exterior map. | `:= sorry`. |

`Invertible x` is retained as structure because it supplies an actual inverse
matrix compatible with Mathlib's `⅟ x`; the API does not choose an inverse
from determinant invertibility.  The finite coordinate type is `Fin r`, which
is exactly the matrix domain and requires no extra `Fintype` argument.

## Concrete-data audit

Both morphisms are explicit.  Their inherited `sorryAx` is confined to the
linear-form compatibility proofs consumed by `KoszulComplex.map` and lower
chain-map law fields.  The isomorphism's additional debt consists only of its
two inverse-law fields.  No forward or inverse function is theorem-selected.

## Exact proof-unit manifest

The following declarations in
`ReasLib/RingTheory/Sequence/Koszul/ChangeOfBasis.lean` have bodies exactly
`:= sorry`:

1. `KoszulComplex.linearForm_matrixTranspose`
2. `KoszulComplex.linearForm_matrixTranspose_comp_inv`
3. `KoszulComplex.matrixLinearCombinationHom_inv_id`
4. `KoszulComplex.matrixLinearCombinationInv_hom_id`
5. `KoszulComplex.matrixLinearCombinationIso_hom_f`

The forward map, inverse map, and isomorphism are concrete data owners.
