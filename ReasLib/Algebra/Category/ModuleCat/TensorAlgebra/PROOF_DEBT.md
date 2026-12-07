# Proof Debt: Universe-General Tensor-Algebra Adjunction

The functor remains Mathlib's `AlgCat.tensorAlgebra`, and the hom-set
equivalence contains explicit data. Deferred terms are only naturality proof
fields.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `TensorAlgebra/Adjunction` | `AlgCat.tensorAlgebra.adj` naturality fields | Evaluate both sides on tensor-algebra generators and use `TensorAlgebra.lift_ι_apply`; the inverse laws are already proved in `homEquiv`. |
