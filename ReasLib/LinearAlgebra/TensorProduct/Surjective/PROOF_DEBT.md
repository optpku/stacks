# API rationale: tensor-order surjectivity bridge

`LinearMap.baseChange` is the canonical `A`-linear extension-of-scalars map,
while `LinearMap.rTensor` is the right-tensor view used by some older source
files.  The two maps have tensor factors in opposite order, so the bridge is a
proposition rather than a definitional alias.  It belongs in the low-level
tensor-product layer because it does not mention prime spectra, finite modules,
or support.

The theorem body is statement-stage proof debt; its intended proof transports
surjectivity across `TensorProduct.comm` and the existing `rTensor_comm` API.  The owner uses only
the `[CommSemiring R]` and `[AddCommMonoid]` module assumptions required by Mathlib; the chapter
bridge may retain stronger source assumptions without weakening this reusable layer.

## Proof-unit manifest

| Declaration | File | Role |
|---|---|---|
| `LinearMap.baseChange_surjective_iff_rTensor_surjective` | `ReasLib/LinearAlgebra/TensorProduct/Surjective.lean` | Low-level tensor-order bridge; its theorem body is exactly `:= sorry`. |
