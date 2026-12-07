# Proof Debt: finite-projective tensor-Hom contraction

| Owner | Statement | Intended proof / API reason |
|---|---|---|
| `TensorProduct.Contraction` | `TensorProduct.rTensorHomToHomRTensor_bijective` | Choose a finite free presentation of `M` from `Module.Finite.exists_comp_eq_id_of_projective`; transport the Mathlib finite-free equivalence through the resulting retract. The theorem is semiring/additive-monoid general because no subtraction is used. |
| `TensorProduct.Contraction` | `Module.FiniteProjective.rTensorHomToHomRTensor_bijective` | Keep an explicit-evidence entry point for callers that hold the reusable conjunction `Module.FiniteProjective R M`, without forcing them to manufacture local `Module.Finite` and `Module.Projective` instances. |

The comparison map itself and its finite-free owner remain Mathlib declarations.  No chapter
imports or tensor-product aggregate edits belong in this leaf; an aggregate import can be added
once the concurrent `ReasLib.LinearAlgebra` session is stable.

## Proof-unit manifest

Both theorem-like declarations have body exactly `:= sorry`:

| Declaration | File |
|---|---|
| `TensorProduct.rTensorHomToHomRTensor_bijective` | `ReasLib/LinearAlgebra/TensorProduct/Contraction.lean` |
| `Module.FiniteProjective.rTensorHomToHomRTensor_bijective` | `ReasLib/LinearAlgebra/TensorProduct/Contraction.lean` |
