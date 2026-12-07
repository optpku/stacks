module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.OpenImmersion.BasicOpen
public import ReasLib.LinearAlgebra.TensorProduct.RightModule
public import ReasLib.RingTheory.QuasiFinite.FiniteType

@[expose] public section

open AlgebraicGeometry
open scoped TensorProduct TensorProduct.Right

universe u v w

namespace Algebra

namespace DualModule

/-- The `B`-module structure on the `A`-linear dual of an `A`-algebra `B`, given by
precomposition with multiplication in `B`. -/
abbrev module (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] :
    Module B (Module.Dual A B) :=
  let smul : B → Module.Dual A B → Module.Dual A B :=
    fun b f ↦ Module.Dual.transpose (LinearMap.mulLeft A b) f
  let one_smul : ∀ f : Module.Dual A B, smul 1 f = f := by
    intro f
    ext x
    change f (1 * x) = f x
    simp
  let mul_smul : ∀ b c : B, ∀ f : Module.Dual A B,
      smul (b * c) f = smul b (smul c f) := by
    intro b c f
    dsimp [smul]
    have h : LinearMap.mulLeft A (b * c) =
        (LinearMap.mulLeft A c).comp (LinearMap.mulLeft A b) := by
      ext x
      change (b * c) * x = c * (b * x)
      calc
        (b * c) * x = (c * b) * x := by rw [mul_comm b c]
        _ = c * (b * x) := by rw [mul_assoc]
    rw [h, Module.Dual.transpose_comp]
    rfl
  let smul_zero : ∀ b : B, smul b 0 = 0 := by
    intro b
    ext x
    change (Module.Dual.transpose (LinearMap.mulLeft A b) (0 : Module.Dual A B)) x = 0
    rw [Module.Dual.transpose_apply]
    simp
  let smul_add : ∀ b : B, ∀ f g : Module.Dual A B,
      smul b (f + g) = smul b f + smul b g := by
    intro b f g
    ext x
    change (f + g) (b * x) = f (b * x) + g (b * x)
    simp
  let add_smul : ∀ b c : B, ∀ f : Module.Dual A B,
      smul (b + c) f = smul b f + smul c f := by
    intro b c f
    ext x
    change f ((b + c) * x) = f (b * x) + f (c * x)
    simp [add_mul]
  let zero_smul : ∀ f : Module.Dual A B, smul 0 f = 0 := by
    intro f
    ext x
    change f (0 * x) = 0
    simp
  { smul := smul
    one_smul := one_smul
    mul_smul := by
      intro b c f
      exact mul_smul b c f
    smul_zero := smul_zero
    smul_add := smul_add
    add_smul := add_smul
    zero_smul := zero_smul }

end DualModule

-- The scoped registration is opt-in because this dual action competes with other module descriptions.
scoped[Algebra.DualModule] attribute [instance 100] Algebra.DualModule.module
open scoped Algebra.DualModule

/- The dual action is compatible with restriction of scalars along `A → C`.
   This is a property of the explicit precomposition action and is exposed in
   the same opt-in scope as that action. -/
instance DualModule.isScalarTower
    (A C : Type u) [CommRing A] [CommRing C] [Algebra A C] :
    IsScalarTower A C (Module.Dual A C) := by
  letI := DualModule.module A C
  refine ⟨?_⟩
  intro a c f
  ext x
  change (Module.Dual.transpose (LinearMap.mulLeft A (a • c)) f) x =
    a • ((Module.Dual.transpose (LinearMap.mulLeft A c) f) x)
  rw [Module.Dual.transpose_apply, Module.Dual.transpose_apply]
  calc
    f ((a • c) * x) = f (a • (c * x)) := by
      congr 1
      simp [Algebra.smul_def, mul_assoc]
    _ = a • f (c * x) := f.map_smul a (c * x)

namespace DualModule

/-- The `A`-linear dual of an `A`-algebra `B`, bundled with its `B`-module structure. -/
abbrev of (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] :
    ModuleCat B :=
  @ModuleCat.of B _ (Module.Dual A B) _ (module A B)

/-- The action in `Algebra.DualModule.of A B` satisfies `(b • f) x = f (b * x)`. -/
theorem smul_apply
    (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    (b x : B) (f : of A B) :
    (b • f : Module.Dual A B) x = (f : Module.Dual A B) (b * x) := by
  rfl

end DualModule

namespace RelativeDualizingModule

/-- The relative dualizing `B`-module associated to a chosen finite factorization
`A → B' → B` whose induced map `Spec B → Spec B'` is an open immersion. -/
def of
    (A : Type u) (B' B : Type v)
    [CommRing A] [CommRing B'] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    (_h_quasiFinite : Algebra.FiniteType.QuasiFinite A B) [Module.Finite A B']
    (_h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B)))) :
    ModuleCat B :=
  @ModuleCat.of B _ (DualModule.of A B' ⊗[B'] B) _ TensorProduct.Right.module

/-- The chosen-factorization relative dualizing module is the scalar extension of
`Algebra.DualModule.of A B'` from `B'` to `B`. -/
theorem of_eq
    (A : Type u) (B' B : Type v)
    [CommRing A] [CommRing B'] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B) [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B)))) :
    RelativeDualizingModule.of A B' B h_quasiFinite h_open =
      @ModuleCat.of B _ (DualModule.of A B' ⊗[B'] B) _ TensorProduct.Right.module := by
  rfl

end RelativeDualizingModule

end Algebra
