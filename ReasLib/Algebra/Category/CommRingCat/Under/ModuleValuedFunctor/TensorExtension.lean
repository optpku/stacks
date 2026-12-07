module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Algebra.Category.Ring.Under.Basic
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Category

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace ModuleValuedFunctor

set_option backward.isDefEq.respectTransparency false in
/-- Extension of scalars sends an `A`-module `M` to the module-valued functor
whose value at an `A`-algebra `B` is `B ⊗[A] M`. -/
noncomputable def tensorExtensionObj (A : CommRingCat.{u}) (M : ModuleCat.{u} A) :
    ModuleValuedFunctor.{u, u} A where
  obj B := (ModuleCat.extendScalars B.hom.hom).obj M
  map {B B'} f :=
    ModuleCat.semilinearMapAddEquiv f.right.hom _ _
      { toFun := fun x ↦ TensorProduct.map
            (CommRingCat.toAlgHom f).toLinearMap LinearMap.id x
        map_add' := by intros; apply map_add
        map_smul' := by
          intro b x
          change B.right ⊗[A] M at x
          change TensorProduct.map (CommRingCat.toAlgHom f).toLinearMap LinearMap.id
            (b • x) = f.right.hom b •
              TensorProduct.map (CommRingCat.toAlgHom f).toLinearMap LinearMap.id x
          induction x using TensorProduct.induction_on with
          | zero => simp only [smul_zero, map_zero]
          | tmul c m =>
            simp only [TensorProduct.smul_tmul', TensorProduct.map_tmul,
              LinearMap.id_apply, AlgHom.toLinearMap_apply, smul_eq_mul, map_mul,
              CommRingCat.toAlgHom_apply]
          | add x y hx hy => simp_all only [smul_add, map_add] }
  map_id B x := by
    change B.right ⊗[A] M at x
    change TensorProduct.map (CommRingCat.toAlgHom (𝟙 B)).toLinearMap LinearMap.id x = x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b m => rfl
    | add x y hx hy => simp_all only [map_add]
  map_comp {B B' B''} f g x := by
    change B.right ⊗[A] M at x
    change TensorProduct.map (CommRingCat.toAlgHom (f ≫ g)).toLinearMap LinearMap.id x =
      TensorProduct.map (CommRingCat.toAlgHom g).toLinearMap LinearMap.id
        (TensorProduct.map (CommRingCat.toAlgHom f).toLinearMap LinearMap.id x)
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b m => rfl
    | add x y hx hy => simp_all only [map_add]

set_option backward.isDefEq.respectTransparency false in
/-- An `A`-linear map induces a morphism between the corresponding
extension-of-scalars module-valued functors. -/
noncomputable def tensorExtensionMap (A : CommRingCat.{u})
    {M N : ModuleCat.{u} A} (f : M ⟶ N) :
    Hom (tensorExtensionObj A M) (tensorExtensionObj A N) where
  app B := (ModuleCat.extendScalars B.hom.hom).map f
  naturality {B B'} g x := by
    change B.right ⊗[A] M at x
    change TensorProduct.map (CommRingCat.toAlgHom g).toLinearMap LinearMap.id
        (TensorProduct.map LinearMap.id f.hom x) =
      TensorProduct.map LinearMap.id f.hom
        (TensorProduct.map (CommRingCat.toAlgHom g).toLinearMap LinearMap.id x)
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b m => rfl
    | add x y hx hy =>
      simp_all only [map_add]

/-- Tensor extension sends identity maps to identity morphisms. -/
theorem tensorExtensionMap_id (A : CommRingCat.{u}) (M : ModuleCat.{u} A) :
    tensorExtensionMap A (𝟙 M) = Hom.id (tensorExtensionObj A M) := by
  apply hom_ext
  intro B
  exact (ModuleCat.extendScalars B.hom.hom).map_id M

/-- Tensor extension sends composites to composites. -/
theorem tensorExtensionMap_comp (A : CommRingCat.{u}) {M N P : ModuleCat.{u} A}
    (f : M ⟶ N) (g : N ⟶ P) :
    tensorExtensionMap A (f ≫ g) =
      Hom.comp (tensorExtensionMap A f) (tensorExtensionMap A g) := by
  apply hom_ext
  intro B
  exact (ModuleCat.extendScalars B.hom.hom).map_comp f g

/-- Extension of scalars as a functor from `A`-modules to the bundled category
of module-valued functors on `A`-algebras. -/
noncomputable def tensorExtensionFunctor (A : CommRingCat.{u}) :
    ModuleCat.{u} A ⥤ bundled.{u, u} A where
  obj M := tensorExtensionObj A M
  map f := tensorExtensionMap A f
  map_id M := tensorExtensionMap_id A M
  map_comp f g := tensorExtensionMap_comp A f g

/-- Evaluating tensor extension at `M` and then at an `A`-algebra `B` gives
the canonical extension of scalars `B ⊗[A] M`. -/
theorem tensorExtensionFunctor_obj_obj (A : CommRingCat.{u}) (M : ModuleCat.{u} A)
    (B : Under A) :
    ((tensorExtensionFunctor A).obj M).obj B =
      (ModuleCat.extendScalars B.hom.hom).obj M := rfl

/-- Coordinates on extension of scalars of a finite free module. The inverse
is the finite sum of the corresponding elementary tensors. -/
noncomputable def tensorExtensionFreeEquiv (A : CommRingCat.{u}) (n : ℕ) (B : Under A) :
    (tensorExtensionObj A (ModuleCat.of A (Fin n → A))).obj B ≃ₗ[B] (Fin n → B) :=
  TensorProduct.piScalarRight A B B (Fin n)

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates of an elementary tensor in a finite free module. -/
@[simp] theorem tensorExtensionFreeEquiv_tmul (A : CommRingCat.{u}) (n : ℕ)
    (B : Under A) (b : B) (a : Fin n → A) :
    tensorExtensionFreeEquiv A n B (b ⊗ₜ[A] a) = fun j ↦ a j • b := by
  change TensorProduct.piScalarRightHom A B B (Fin n) (b ⊗ₜ[A] a) = _
  exact TensorProduct.piScalarRightHom_tmul A B B (Fin n) b a

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate equivalence commutes with algebra transition maps. -/
theorem tensorExtensionFreeEquiv_naturality (A : CommRingCat.{u}) (n : ℕ)
    {B C : Under A} (f : B ⟶ C)
    (x : (tensorExtensionObj A (ModuleCat.of A (Fin n → A))).obj B) :
    tensorExtensionFreeEquiv A n C
        ((tensorExtensionObj A (ModuleCat.of A (Fin n → A))).map f x) =
      fun j ↦ f.right (tensorExtensionFreeEquiv A n B x j) := by
  change B.right ⊗[A] (Fin n → A) at x
  change TensorProduct.piScalarRight A C C (Fin n)
      (TensorProduct.map (CommRingCat.toAlgHom f).toLinearMap LinearMap.id x) =
    fun j ↦ f.right (TensorProduct.piScalarRight A B B (Fin n) x j)
  induction x using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, Pi.zero_apply]
    rfl
  | tmul b a =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    funext j
    exact ((CommRingCat.toAlgHom f).toLinearMap.map_smul (a j) b).symm
  | add x y hx hy =>
    simp only [map_add, hx, hy, Pi.add_apply]
    rfl

end ModuleValuedFunctor
