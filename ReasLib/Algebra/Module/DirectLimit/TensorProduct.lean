module

public import Mathlib.LinearAlgebra.TensorProduct.DirectLimit

@[expose] public section

open scoped TensorProduct

universe u v w z

namespace Module.DirectLimit

/-- Deprecated compatibility wrapper for `(TensorProduct.directLimitRight f M).symm`.
Use `TensorProduct.directLimitRight_symm_of_tmul` for its computation on pure tensors. -/
@[deprecated "Use (TensorProduct.directLimitRight f M).symm instead"
  (since := "2026-11-14")]
noncomputable def tensorProductRight
    {R : Type u} [CommSemiring R]
    {ι : Type v} [DecidableEq ι] [Preorder ι]
    {G : ι → Type w} [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
    (f : ∀ i j, i ≤ j → G i →ₗ[R] G j)
    (M : Type z) [AddCommMonoid M] [Module R M] :
    DirectLimit (fun i ↦ M ⊗[R] G i) (fun i j h ↦ LinearMap.lTensor M (f i j h)) ≃ₗ[R]
      M ⊗[R] DirectLimit G f :=
  (TensorProduct.directLimitRight f M).symm

end Module.DirectLimit
