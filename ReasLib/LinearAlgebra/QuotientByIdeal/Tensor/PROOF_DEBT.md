# Proof Debt: Tensor Compatibility for Quotient Maps

## API rationale

| API | Design reason |
| --- | --- |
| `LinearMap.quotientMapByIdeal_lTensor_naturality` | This is the structural owner: it records the commutative square between quotienting by `J • ⊤` and tensoring with `R ⧸ J`.  Keeping the bundled linear-map equality exposes a reusable naturality statement rather than baking injectivity into the construction. |
| `LinearMap.quotientMapByIdeal_injective_iff_lTensor_injective` | The left-tensor form matches Mathlib's canonical `TensorProduct.quotTensorEquivQuotSMul` orientation and lets callers transport injectivity without rebuilding an equivalence ladder. |
| `LinearMap.quotientMapByIdeal_injective_iff_rTensor_injective` | Universal-injectivity APIs in this project test `f.rTensor Q`; the right-tensor companion removes repeated commutativity conversions at every consumer.  It is a theorem view of the same quotient map, not a second data owner. |

The leaf keeps only `CommRing R` and ordinary module hypotheses.  Finite generation, flatness,
and universal injectivity belong to consumers; none is needed for the tensor/quotient
identification itself.

## Proof units

| Proof unit | Required mathematical content |
| --- | --- |
| `LinearMap.quotientMapByIdeal_lTensor_naturality` | Check the square on quotient representatives using `TensorProduct.quotTensorEquivQuotSMul` and the definition of `quotientMapByIdeal`. |
| `LinearMap.quotientMapByIdeal_injective_iff_lTensor_injective` | Transport injectivity across the two vertical linear equivalences in the naturality square. |
| `LinearMap.quotientMapByIdeal_injective_iff_rTensor_injective` | Combine the left-tensor criterion with the canonical tensor-factor commutation equivalence. |

All three declarations are Prop-valued statement-stage proof units in
`ReasLib/LinearAlgebra/QuotientByIdeal/Tensor.lean`; this leaf introduces no concrete data or
choice.
