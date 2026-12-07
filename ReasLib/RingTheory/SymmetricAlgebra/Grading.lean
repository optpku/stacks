module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The canonical grading of a symmetric algebra

The degree `n` piece is the `n`th power of the image of the generating module.
The symmetric-algebra universal property gives its homogeneous decomposition;
recombination and decomposition are inverse without any freeness hypothesis.
-/

@[expose] public section

noncomputable section

universe u v

namespace SymmetricAlgebra

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- The canonical grading of the symmetric algebra by powers of its degree-one image. -/
abbrev grading (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] :
    ℕ → Submodule R (SymmetricAlgebra R M) :=
  (LinearMap.range (SymmetricAlgebra.ι R M : M →ₗ[R] SymmetricAlgebra R M) ^ ·)

/-- The degree-one generator map into the direct sum of the canonical graded pieces. -/
noncomputable def gradedAlgebraGenerator :
    M →ₗ[R] DirectSum ℕ (fun n ↦ ↥(grading R M n)) :=
  DirectSum.lof R ℕ (fun n ↦ ↥(grading R M n)) 1 ∘ₗ
    (SymmetricAlgebra.ι R M).codRestrict _ fun x ↦ by
      simp [grading]

/-- The homogeneous decomposition map of the symmetric algebra. -/
noncomputable def gradedAlgebraDecompose :
    SymmetricAlgebra R M →ₐ[R] DirectSum ℕ (fun n ↦ ↥(grading R M n)) :=
  SymmetricAlgebra.lift gradedAlgebraGenerator

/-- Recombining the homogeneous decomposition is the identity. -/
theorem gradedAlgebraDecompose_rightInv :
    (DirectSum.coeAlgHom (grading R M)).comp gradedAlgebraDecompose =
      AlgHom.id R (SymmetricAlgebra R M) := by
  ext m
  simp [gradedAlgebraDecompose, gradedAlgebraGenerator, DirectSum.lof_eq_of]

/-- A homogeneous element decomposes into its given direct-sum component. -/
theorem gradedAlgebraDecompose_leftInv (n : ℕ) (x : grading R M n) :
    gradedAlgebraDecompose x = DirectSum.of (fun d ↦ ↥(grading R M d)) n x := by
  obtain ⟨x, hx⟩ := x
  change SymmetricAlgebra.lift gradedAlgebraGenerator x = _
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, DirectSum.algebraMap_apply]
    rfl
  | add x y i hx hy ihx ihy =>
    rw [map_add, ihx, ihy, ← map_add]
    rfl
  | mem_mul m hm i x hx ih =>
    obtain ⟨m, rfl⟩ := hm
    rw [map_mul, ih, SymmetricAlgebra.lift_ι_apply]
    change DirectSum.of _ 1 _ * DirectSum.of _ i _ = _
    rw [DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm _ _) rfl)

/-- The powers-of-degree-one decomposition gives the canonical grading on a symmetric algebra. -/
noncomputable instance gradingGradedAlgebra : GradedAlgebra (grading R M) :=
  GradedAlgebra.ofAlgHom (grading R M) gradedAlgebraDecompose
    gradedAlgebraDecompose_rightInv gradedAlgebraDecompose_leftInv

/-- Symmetric-algebra generators are homogeneous of degree one. -/
theorem generator_mem_degreeOne (x : M) :
    SymmetricAlgebra.ι R M x ∈ grading R M 1 := by
  simpa only [grading, pow_one] using LinearMap.mem_range_self (SymmetricAlgebra.ι R M) x

end SymmetricAlgebra
