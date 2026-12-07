module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Restriction
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Underlying

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleValuedFunctor

/-- The full category of adequate module-valued functors on `Alg_A`, using the
canonical tensor-extension functor. -/
abbrev Adeq (A : CommRingCat.{u}) := TensorAdeq A

/-- Every object of `Adeq A` is adequate. -/
theorem Adeq.adequate {A : CommRingCat.{u}} (F : Adeq A) :
    TensorAdequate F.obj := F.property

attribute [local instance] bundledHasZeroMorphisms bundledHasKernels

/-- An additive comparison with a tensor-kernel presentation implies tensor
adequacy provided its component at every `A`-algebra `B` is `B`-linear.

The comparison is with the underlying functor of the kernel in the category of
module-valued functors, so the target has its specified `B`-module structure.
Adequacy after forgetting to additive functors alone does not suffice: for
example, Frobenius-twisting the scalar action preserves the underlying additive
functor but does not preserve this linearity condition. -/
theorem tensorAdequate_of_underlyingAdequate {A : CommRingCat.{u}}
    {F : bundled A}
    (hF : ∃ (M N : ModuleCat.{u} A) (f : M ⟶ N)
      (e : F.toFunctor ≅
        (kernel ((tensorExtensionFunctor A).map f)).toFunctor),
      ∀ (B : Under A) (b : B.right) (x : F.obj B),
        e.hom.app B (b • x) =
          @SMul.smul B.right ((kernel ((tensorExtensionFunctor A).map f)).obj B)
            inferInstance b (e.hom.app B x)) :
    TensorAdequate F := by
  rcases hF with ⟨M, N, f, e, hlinear⟩
  let G : bundled A := kernel ((tensorExtensionFunctor A).map f)
  let eB (B : Under A) : F.obj B ≃ₗ[B.right] G.obj B :=
    { toFun := fun x ↦ e.hom.app B x
      invFun := fun y ↦ e.inv.app B y
      left_inv := fun x ↦ Iso.hom_inv_id_apply (e.app B) x
      right_inv := fun y ↦ Iso.inv_hom_id_apply (e.app B) y
      map_add' := fun x y ↦ (e.hom.app B).hom.map_add x y
      map_smul' := hlinear B }
  let α : F ⟶ G :=
    { app := fun B ↦ ModuleCat.ofHom (eB B).toLinearMap
      naturality := by
        intro B B' g x
        exact (ConcreteCategory.congr_hom (e.hom.naturality g) x).symm }
  let β : G ⟶ F :=
    { app := fun B ↦ ModuleCat.ofHom (eB B).symm.toLinearMap
      naturality := by
        intro B B' g x
        exact (ConcreteCategory.congr_hom (e.inv.naturality g) x).symm }
  refine ⟨M, N, f, ⟨{ hom := α, inv := β, hom_inv_id := ?_, inv_hom_id := ?_ }⟩⟩
  · apply hom_ext
    intro B
    ext x
    exact Iso.hom_inv_id_apply (e.app B) x
  · apply hom_ext
    intro B
    ext x
    exact Iso.inv_hom_id_apply (e.app B) x

end ModuleValuedFunctor
