module

public import Mathlib.RingTheory.GradedAlgebra.TensorProduct

/-! # Grading and canonical inclusion for scalar extension -/

@[expose] public section
open scoped TensorProduct
noncomputable section
universe u
namespace AlgebraicGeometry
section
variable {R R' A : Type u} [CommRing R] [CommRing R'] [CommRing A]
variable [Algebra R R'] [Algebra R A]
variable (calA : Nat → Submodule R A) [GradedAlgebra calA]

/-- The grading on the tensor-product base change of a graded `R`-algebra. -/
abbrev tensorProductBaseChangeGrading : Nat -> Submodule R' (R' ⊗[R] A) :=
  fun n => (calA n).baseChange R'

omit [GradedAlgebra calA] in
/-- The canonical map into a tensor-product base change preserves each homogeneous piece. -/
theorem tensorProductBaseChangePsi_map_mem
    (i : Nat) (x : A) (hx : x ∈ calA i) :
    (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := A)) x ∈
      tensorProductBaseChangeGrading calA i := by
  change (1 : R') ⊗ₜ[R] x ∈ (calA i).baseChange R'
  exact Submodule.tmul_mem_baseChange_of_mem (A := R') (p := calA i) (1 : R') hx

/-- The canonical graded map from a graded algebra to its tensor-product base change. -/
abbrev tensorProductBaseChangePsi :
    calA →+*ᵍ (tensorProductBaseChangeGrading calA : Nat -> Submodule R' (R' ⊗[R] A)) where
  __ := (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := A)).toRingHom
  map_mem := fun {i x} hx => tensorProductBaseChangePsi_map_mem calA i x hx

end
end AlgebraicGeometry
