# Right tensor-product algebra scope: API rationale

`Algebra.TensorProduct.Right` is an opt-in scope for Mathlib's existing
`Algebra.TensorProduct.rightAlgebra` instance.  A global instance would conflict with the equally
canonical left-factor algebra action on self-tensor products, while copying the structure would
create a second definitionally distinct candidate.  A scoped attribute therefore gives callers
the exact Mathlib data only where they explicitly select the right orientation.

The accompanying synthesis checks verify both `Algebra B (A ⊗[R] B)` and its canonical
`IsScalarTower R B (A ⊗[R] B)`.  This leaf introduces no declaration and has no proof debt.
