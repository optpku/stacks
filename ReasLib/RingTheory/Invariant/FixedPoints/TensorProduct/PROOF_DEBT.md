# Fixed-point tensor specialization proof debt

This leaf owns the fixed-subring specialization of Stacks tag `0BRG`.

## API design

| API | Design reason |
| --- | --- |
| `FixedPoints.Tensor.baseChange` | Names the exact tensor product used throughout the source and keeps the fixed-subring scalar ring visible. It is an abbreviation, not a second tensor construction. |
| `FixedPoints.Tensor.fixed` | Specializes the generic right-action `fixedSubalgebra`; using an abbreviation preserves definitional access to the canonical owner. |
| `FixedPoints.Tensor.fixedPointsMap` | Specializes the generic `toFixed` map. The map data is the explicit left tensor inclusion with a restricted codomain, not a newly selected homomorphism. |
| `fixedPointsMap_apply` | Gives the coercion-level value required by ambient tensor calculations without forcing clients to unfold the codomain restriction. |
| `fixedPointsMap_val_comp` | Gives the bundled `AlgHom` composition form used for kernel and polynomial-map rewrites. |
| `exists_monic_ambient` | Preserves the source-facing equation in the ambient tensor product; this is useful when a consumer has not moved its element into the fixed subalgebra. |
| `exists_monic` | Is the canonical fixed-subalgebra formulation and reuses the same `fixedPointsMap` on coefficients. |
| `kernel_pow` | Uses the kernel of the canonical fixed-points map, so the subtype carries the vanishing proof and downstream statements do not repeat it. |
| `kernel_pow_ambient` | Keeps the source-facing kernel of `includeLeft`; it is a bridge, not a second kernel theory. |
| `kernel_pow_of_map_eq_zero` | Provides the ergonomic predicate form for callers that already have an equality rather than a kernel subtype. |

The finite-group hypothesis is introduced only for orbit-polynomial and power statements.  The
base change, fixed subalgebra, and canonical map retain only the assumptions needed by their
generic owners.  No local instance or notation is exported.

## Concrete data audit

`baseChange` and `fixed` are transparent views of existing owners.  `fixedPointsMap` is the
explicit generic `Algebra.TensorProduct.RightAction.toFixed` map.  A whole-declaration axiom audit
may report `sorryAx` inherited from the proposition-valued fixed-membership proof used by
`AlgHom.codRestrict`; its underlying function and algebra-hom operations are explicit.

## Proof unit manifest

| Declaration | Proof body | Status |
| --- | --- | --- |
| `FixedPoints.Tensor.fixedPointsMap_apply` | `:= sorry` | pending |
| `FixedPoints.Tensor.fixedPointsMap_val_comp` | `:= sorry` | pending |
| `FixedPoints.Tensor.exists_monic_ambient` | `:= sorry` | pending |
| `FixedPoints.Tensor.exists_monic` | `:= sorry` | pending |
| `FixedPoints.Tensor.kernel_pow` | `:= sorry` | pending |
| `FixedPoints.Tensor.kernel_pow_ambient` | `:= sorry` | pending |
| `FixedPoints.Tensor.kernel_pow_of_map_eq_zero` | `:= sorry` | pending |

The proof route is to transport the generic right-action and invariant-tensor results through the
definitional fixed-subring specialization.  The ambient variants additionally use subtype
coercion and the equality of the codomain-restricted and ambient kernels.
