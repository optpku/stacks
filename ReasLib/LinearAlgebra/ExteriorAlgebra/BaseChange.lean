module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.Tactic.CrossRefAttribute
import Mathlib.Tactic.NoncommRing

/-!
# Exterior algebras and base change

@stack 0C6F
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace IsBaseChange

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {N : Type x} [AddCommGroup N] [Module R N] [Module A N]
variable [IsScalarTower R A N]
variable {f : M →ₗ[R] N}

/-- Scalar extension of the degree-one map still has square-zero values. -/
theorem exteriorAlgebra_baseChange_sq_zero (z : A ⊗[R] M) :
    (ExteriorAlgebra.ι R).baseChange A z * (ExteriorAlgebra.ι R).baseChange A z = 0 := by
  let g := (ExteriorAlgebra.ι R : M →ₗ[R] ExteriorAlgebra R M).baseChange A
  have hanti (z t : A ⊗[R] M) : g z * g t + g t * g z = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' =>
      simp only [map_add, add_mul, mul_add]
      calc
        _ = (g z * g t + g t * g z) + (g z' * g t + g t * g z') := by abel
        _ = 0 := by rw [hz, hz']; simp
    | tmul a m =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' =>
        simp only [map_add, add_mul, mul_add]
        calc
          _ = (g (a ⊗ₜ[R] m) * g t + g t * g (a ⊗ₜ[R] m)) +
            (g (a ⊗ₜ[R] m) * g t' + g t' * g (a ⊗ₜ[R] m)) := by abel
          _ = 0 := by rw [ht, ht']; simp
      | tmul c n =>
        change (a ⊗ₜ[R] ExteriorAlgebra.ι R m) * (c ⊗ₜ[R] ExteriorAlgebra.ι R n) +
          (c ⊗ₜ[R] ExteriorAlgebra.ι R n) * (a ⊗ₜ[R] ExteriorAlgebra.ι R m) = 0
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_comm c a,
          ← TensorProduct.tmul_add, ExteriorAlgebra.ι_add_mul_swap, TensorProduct.tmul_zero]
  change g z * g z = 0
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    change (a ⊗ₜ[R] ExteriorAlgebra.ι R m) * (a ⊗ₜ[R] ExteriorAlgebra.ι R m) = 0
    simp [Algebra.TensorProduct.tmul_mul_tmul, ExteriorAlgebra.ι_sq_zero]
  | add z t hz ht =>
    rw [map_add]
    calc
      _ = g z * g z + g t * g t + (g z * g t + g t * g z) := by noncomm_ring
      _ = 0 := by rw [hz, ht, hanti]; simp

/-- Exterior algebra commutes with an arbitrary module base change. -/
@[stacks 0C6F "exterior algebra under module base change"]
noncomputable def exteriorAlgebraEquiv (h : IsBaseChange A f) :
    A ⊗[R] ExteriorAlgebra R M ≃ₐ[A] ExteriorAlgebra A N := by
  letI : Algebra R (ExteriorAlgebra A N) :=
    Algebra.compHom (ExteriorAlgebra A N) (algebraMap R A)
  letI : IsScalarTower R A (ExteriorAlgebra A N) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let forward : A ⊗[R] ExteriorAlgebra R M →ₐ[A] ExteriorAlgebra A N :=
    AlgHom.liftEquiv R A (ExteriorAlgebra R M) (ExteriorAlgebra A N)
      (ExteriorAlgebra.lift R
        ⟨((ExteriorAlgebra.ι A).restrictScalars R).comp f,
          fun m => ExteriorAlgebra.ι_sq_zero (f m)⟩)
  let inverse : ExteriorAlgebra A N →ₐ[A] A ⊗[R] ExteriorAlgebra R M :=
    ExteriorAlgebra.lift A
      ⟨((ExteriorAlgebra.ι R).baseChange A).comp h.equiv.symm.toLinearMap, by
        intro n
        exact exteriorAlgebra_baseChange_sq_zero (h.equiv.symm n)⟩
  refine AlgEquiv.ofAlgHom forward inverse ?_ ?_
  · apply ExteriorAlgebra.hom_ext
    apply h.algHom_ext
    intro m
    simp [forward, inverse, AlgHom.comp_toLinearMap]
  · apply (AlgHom.liftEquiv R A (ExteriorAlgebra R M)
      (A ⊗[R] ExteriorAlgebra R M)).symm.injective
    apply ExteriorAlgebra.hom_ext
    ext m
    simp [forward, inverse]

/-- The exterior-algebra base-change equivalence on source generators. -/
@[simp, stacks 0C6F "exterior algebra base change on generators"]
theorem exteriorAlgebraEquiv_tmul_ι (h : IsBaseChange A f) (a : A) (m : M) :
    h.exteriorAlgebraEquiv (a ⊗ₜ[R] ExteriorAlgebra.ι R m) =
      a • ExteriorAlgebra.ι A (f m) := by
  simp [exteriorAlgebraEquiv]

/-- The inverse exterior-algebra equivalence on arbitrary target generators. -/
@[simp, stacks 0C6F "inverse exterior algebra base change on generators"]
theorem exteriorAlgebraEquiv_symm_apply_ι (h : IsBaseChange A f) (x : N) :
    h.exteriorAlgebraEquiv.symm (ExteriorAlgebra.ι A x) =
      (ExteriorAlgebra.ι R).baseChange A (h.equiv.symm x) := by
  simp [exteriorAlgebraEquiv]

end IsBaseChange
