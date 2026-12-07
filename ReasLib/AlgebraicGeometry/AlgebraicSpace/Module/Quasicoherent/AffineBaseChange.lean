module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.Qcqs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Affine base change for quasi-coherent modules

The canonical base-change comparison for quasi-coherent modules is invertible along an affine
morphism of algebraic spaces.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

open scoped TensorProduct

/-- The ring-level inverse for affine base change, before transporting to sheaves.
It is assembled from the tensor commutor and `AlgebraTensorModule.cancelBaseChange`;
both directions are explicit. The tensor factors are ordered so that the source
uses the usual left `A`-algebra structure. No finiteness or flatness is needed. -/
def affineBaseChangeTensorEquiv
    (R A B M : Type*) [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] [AddCommMonoid M]
    [Module R M] [Module A M] [IsScalarTower R A M] :
    letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := A) (B := B)
    ((A ⊗[R] B) ⊗[A] M) ≃ₗ[B] B ⊗[R] M := by
  letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := A) (B := B)
  let e : ((A ⊗[R] B) ⊗[A] M) ≃ₗ[R] B ⊗[R] M :=
    (((TensorProduct.comm A (A ⊗[R] B) M).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A M B)).restrictScalars R).trans
        (TensorProduct.comm R M B)
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro b x
  change e (b • x) = b • e x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul t m =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      change e ((b • (a ⊗ₜ[R] c)) ⊗ₜ[A] m) = b • e ((a ⊗ₜ[R] c) ⊗ₜ[A] m)
      simp [e, Algebra.smul_def, Algebra.TensorProduct.right_algebraMap_apply]
      exact TensorProduct.smul_tmul' b c (a • m)
    | add t t' ht ht' => simp_all only [smul_add, TensorProduct.add_tmul, map_add]
  | add x y hx hy => simp_all only [smul_add, map_add]

@[simp]
theorem affineBaseChangeTensorEquiv_tmul
    (R A B M : Type*) [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] [AddCommMonoid M]
    [Module R M] [Module A M] [IsScalarTower R A M]
    (a : A) (b : B) (m : M) :
    affineBaseChangeTensorEquiv R A B M ((a ⊗ₜ[R] b) ⊗ₜ[A] m) = b ⊗ₜ[R] (a • m) := by
  rfl

@[simp]
theorem affineBaseChangeTensorEquiv_symm_tmul
    (R A B M : Type*) [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] [AddCommMonoid M]
    [Module R M] [Module A M] [IsScalarTower R A M]
    (b : B) (m : M) :
    (affineBaseChangeTensorEquiv R A B M).symm (b ⊗ₜ[R] m) = (1 ⊗ₜ[R] b) ⊗ₜ[A] m := by
  rfl

/-- The affine tensor comparison is natural in the module. -/
theorem affineBaseChangeTensorEquiv_naturality
    (R A B M N : Type*) [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module A M] [IsScalarTower R A M]
    [Module R N] [Module A N] [IsScalarTower R A N]
    (f : M →ₗ[A] N) (x : (A ⊗[R] B) ⊗[A] M) :
    affineBaseChangeTensorEquiv R A B N
        (TensorProduct.map (LinearMap.id : A ⊗[R] B →ₗ[A] A ⊗[R] B) f x) =
      (f.restrictScalars R).baseChange B (affineBaseChangeTensorEquiv R A B M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul t m =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add t t' ht ht' => simpa only [TensorProduct.add_tmul, map_add] using congrArg₂ (· + ·) ht ht'
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy


variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- The canonical base-change map for a quasi-coherent module along an affine morphism of
algebraic spaces is an isomorphism for every cartesian square. -/
instance isIso_baseChange_of_affine {X' Y' : AlgebraicSpace S}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h_cart : IsPullback g' f' f g) [Affine f] (F : X.Modules) [F.IsQuasicoherent] :
    IsIso ((Modules.baseChange h_cart.w).app F) :=
  sorry

/-- Pushforward of a quasi-coherent module along an affine morphism of algebraic spaces commutes
with arbitrary cartesian base change. -/
theorem affineBaseChange_pushforward_isomorphic {X' Y' : AlgebraicSpace S}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (h_cart : IsPullback g' f' f g) [Affine f] (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    IsIsomorphic ((pullback g).obj ((pushforward f).obj ℱ))
      ((pushforward f').obj ((pullback g').obj ℱ)) :=
  ⟨@asIso _ _ _ _ ((Modules.baseChange h_cart.w).app ℱ)
    (isIso_baseChange_of_affine g' f' f g h_cart ℱ)⟩

end AlgebraicGeometry.AlgebraicSpace.Modules
