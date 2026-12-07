module

public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.Algebra.Module.Bimodule.RelativeTensor
public import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat objects in `ModuleCat`

This file identifies algebraic flatness of a module with flatness of the corresponding object in
the monoidal category of modules.  The categorical predicate remains the shared owner; the
algebraic predicate is its concrete `ModuleCat` view.

For general rings, the explicit relative tensor coordinates in a basis of the left factor
give the free-module injectivity calculation without a monoidal structure on left modules.

@stack 064K
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- The object property on `ModuleCat R` defined by algebraic flatness over `R`. -/
@[stacks 0D2I "flat module object property"]
def flat (R : Type u) [CommRing R] : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ Module.Flat R M

/-- The full subcategory of algebraically flat `R`-modules. -/
@[stacks 0D2I "category of flat modules"]
abbrev Flat (R : Type u) [CommRing R] := (flat.{u, v} R).FullSubcategory

/-- Algebraic flatness is closed under isomorphisms in `ModuleCat`. -/
@[stacks 0D2I "flat modules are closed under isomorphisms"]
instance flat.isClosedUnderIsomorphisms (R : Type u) [CommRing R] :
    (flat.{u, v} R).IsClosedUnderIsomorphisms := sorry

/-- For a bundled module, categorical monoidal flatness is equivalent to algebraic module
flatness. -/
@[stacks 064K "module-flat bridge"]
theorem isFlat_iff_module_flat (M : ModuleCat.{u} R) :
    MonoidalCategory.IsFlat M ↔ Module.Flat R M := sorry

/-- An algebraically flat bundled module is flat as an object of its monoidal category. -/
instance isFlat_of_moduleFlat (M : ModuleCat.{u} R) [Module.Flat R M] :
    MonoidalCategory.IsFlat M := sorry

/- The following two declarations are categorical adapters, not a second owner of flatness. -/

/-- Algebraic flatness of a bundled module is transported across a `ModuleCat` isomorphism.

The isomorphism is an explicit argument because it is chosen comparison data, while the
flatness predicate itself remains the algebraic `Module.Flat` owner. -/
@[stacks 064K "module-flat transport across an isomorphism"]
theorem moduleFlat_of_iso {M N : ModuleCat.{v} R} (e : M ≅ N) [Module.Flat R M] :
    Module.Flat R N := sorry

/-- Algebraic flatness is invariant under a `ModuleCat` isomorphism. -/
@[stacks 064K "module-flat isomorphism invariance"]
theorem moduleFlat_iff_of_iso {M N : ModuleCat.{v} R} (e : M ≅ N) :
    Module.Flat R M ↔ Module.Flat R N := sorry


end ModuleCat

namespace Module.Bimodule.RelativeTensor

noncomputable section

variable {A : Type*} [Ring A] {M N : Type*}
variable [AddCommGroup M] [Module Aᵐᵒᵖ M] [AddCommGroup N] [Module A N]
variable {ι : Type*} (b : Module.Basis ι A N)

/-- Coordinates of a relative pure tensor in a specified basis of the left module.
The coefficient acts on the right of the first factor. -/
def basisRightPair : M →ₗ[ℤ] N →ₗ[ℤ] (ι →₀ M) :=
  LinearMap.mk₂ ℤ
    (fun m n ↦ Finsupp.mapRange (fun a : A ↦ MulOpposite.op a • m)
      (by simp) (b.repr n))
    (by intros; ext i; simp [smul_add])
    (by
      intro c m n
      ext i
      change MulOpposite.op (b.repr n i) • (c • m) =
        c • (MulOpposite.op (b.repr n i) • m)
      exact smul_comm _ _ _)
    (by intros; ext i; simp [add_smul])
    (by
      intro c m n
      ext i
      change MulOpposite.op (b.repr (c • n) i) • m =
        c • (MulOpposite.op (b.repr n i) • m)
      exact ((AddMonoidHom.mk' (fun a : A ↦ MulOpposite.op a • m)
        (fun a a' ↦ by rw [MulOpposite.op_add, add_smul])).comp
          (b.coord i).toAddMonoidHom).map_zsmul c n)

theorem basisRightPair_balanced (a : A) (m : M) (n : N) :
    basisRightPair b (MulOpposite.op a • m) n = basisRightPair b m (a • n) := by
  ext i
  simp [basisRightPair, ← mul_smul]

/-- The explicit coordinate map out of the balancing quotient. -/
def basisRight : Product (R := ℤ) (A := A) (M := M) (N := N) →ₗ[ℤ] (ι →₀ M) :=
  lift (basisRightPair b) (basisRightPair_balanced b)

@[simp] theorem basisRight_tmul (m : M) (n : N) (i : ι) :
    basisRight b (tmul (R := ℤ) (A := A) m n) i =
      MulOpposite.op (b.repr n i) • m := rfl

/-- The inverse sends a finitely supported family to the sum of its basis tensors. -/
def basisRightInv : (ι →₀ M) →ₗ[ℤ] Product (R := ℤ) (A := A) (M := M) (N := N) :=
  Finsupp.lsum ℤ (fun i ↦ tmulLeft (R := ℤ) (A := A) (b i))

@[simp] theorem basisRightInv_single (i : ι) (m : M) :
    basisRightInv b (Finsupp.single i m) = tmul (R := ℤ) (A := A) m (b i) :=
  Finsupp.lsum_single (S := ℤ) _ i m

theorem basisRightInv_basisRight (x : Product (R := ℤ) (A := A) (M := M) (N := N)) :
    basisRightInv b (basisRight b x) = x := by
  induction x using RelativeTensor.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m n =>
      change (Finsupp.mapRange (fun a : A ↦ MulOpposite.op a • m)
        (by simp) (b.repr n)).sum
        (fun i m' ↦ tmul (R := ℤ) (A := A) m' (b i)) = _
      rw [Finsupp.sum_mapRange_index]
      · simp only [tmul_balance]
        change (b.repr n).sum
          (fun i a ↦ (tmulRight (R := ℤ) (A := A) m) (a • b i)) = _
        rw [← map_finsuppSum (tmulRight (R := ℤ) (A := A) m)]
        exact congrArg (tmulRight (R := ℤ) (A := A) m) (b.linearCombination_repr n)
      · intro i
        exact (tmulLeft (R := ℤ) (A := A) (b i)).map_zero

theorem basisRight_basisRightInv (x : ι →₀ M) :
    basisRight b (basisRightInv b x) = x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i m =>
      rw [basisRightInv, Finsupp.lsum_single]
      ext j
      change basisRight b (tmul (R := ℤ) (A := A) m (b i)) j = _
      by_cases h : i = j <;> simp [basisRight_tmul, b.repr_self, h]

/-- Tensoring a free left module is the direct sum of copies of the right module.
Both directions are given by coordinates and finite sums, without an inverse choice. -/
def basisRightEquiv : Product (R := ℤ) (A := A) (M := M) (N := N) ≃ₗ[ℤ] (ι →₀ M) :=
  { basisRight b with
    invFun := basisRightInv b
    left_inv := basisRightInv_basisRight b
    right_inv := basisRight_basisRightInv b }

/-- A map on relative tensors with a free left factor preserves injectivity.
The hypothesis on pure tensors specifies the actual induced map. -/
theorem injective_of_free_left
    {M' : Type*} [AddCommGroup M'] [Module Aᵐᵒᵖ M'] [Module.Free A N]
    (f : M →ₗ[Aᵐᵒᵖ] M') (hf : Function.Injective f)
    (t : Product (R := ℤ) (A := A) (M := M) (N := N) →+
      Product (R := ℤ) (A := A) (M := M') (N := N))
    (ht : ∀ m n, t (tmul (R := ℤ) (A := A) m n) = tmul (R := ℤ) (A := A) (f m) n) :
    Function.Injective t := by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis A N
  have h (x) : basisRight b (t x) =
      Finsupp.mapRange f (map_zero f) (basisRight b x) := by
    induction x using RelativeTensor.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy, Finsupp.mapRange_add]
    | tmul m n => ext i; simp [ht, basisRight_tmul, f.map_smul]
  intro x y hxy
  apply (basisRightEquiv (M := M) b).injective
  ext i
  apply hf
  exact congrArg (fun z : ι →₀ M' ↦ z i) ((h x).symm.trans ((congrArg (basisRight b) hxy).trans (h y)))

end

end Module.Bimodule.RelativeTensor
