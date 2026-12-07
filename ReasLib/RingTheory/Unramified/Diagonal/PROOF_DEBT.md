# Proof Debt: Formally Unramified Diagonals

The concrete diagonal element is Mathlib's
`Algebra.FormallyUnramified.elem`; it has no `sorryAx` dependency.  This leaf
adds only Prop-valued specifications and localization statements.

| Proof unit | Required mathematical content |
|---|---|
| `Algebra.FormallyUnramified.Diagonal.elem_isIdempotent` | Use centrality of the separability element and that tensor multiplication sends it to `1`. |
| `Algebra.FormallyUnramified.Diagonal.ker_eq_span_one_sub` | Identify the cotangent ideal with the tensor-multiplication kernel and with the complementary idempotent ideal. |
| `Algebra.FormallyUnramified.Diagonal.isIdempotentLocalization` | Apply the surjective-kernel constructor to tensor multiplication and the two diagonal specifications. |
| `exists_idempotent_tensorProduct_self_isLocalization_of_unramified` | Compatibility conversion from the map-level localization statement to the legacy `IsLocalization.Away` result type. |

