module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.CategoryTheory
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.CategoryTheory.Monoidal.Flat

/-!
# Flat presheaves of modules

This file specializes monoidal flatness to module presheaves and owns flat morphisms of
commutative-ring-valued presheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open PresheafOfModules.Monoidal

noncomputable section

universe u v w

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C]

/-- Flatness of a module presheaf, specialized from the monoidal-category owner.  Exactness of
`tensorRight ℱ` is the canonical field `CategoryTheory.MonoidalCategory.IsFlat.exact_tensor`. -/
@[stacks 03ER "presheaf modules"]
abbrev IsFlat {𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}}
    (ℱ : PresheafOfModules (ringPresheaf 𝒪)) : Prop :=
  CategoryTheory.MonoidalCategory.IsFlat ℱ

/-- A morphism of commutative-ring-valued presheaves is flat when its target, restricted to a
module over the source, is flat. -/
def IsFlatHom {𝒪 𝒪' : Cᵒᵖ ⥤ CommRingCat.{w}} (α : 𝒪 ⟶ 𝒪') : Prop :=
  IsFlat ((PresheafOfModules.restrictScalars (presheafStructureMap α)).obj
    (PresheafOfModules.unit (ringPresheaf 𝒪')))

/-- Presheaf flatness of a ring morphism is flatness of the restricted target unit module. -/
theorem isFlatHom_iff {𝒪 𝒪' : Cᵒᵖ ⥤ CommRingCat.{w}} (α : 𝒪 ⟶ 𝒪') :
    IsFlatHom α ↔
      IsFlat ((PresheafOfModules.restrictScalars (presheafStructureMap α)).obj
        (PresheafOfModules.unit (ringPresheaf 𝒪'))) := Iff.rfl

/-- The structure presheaf, regarded as a module over itself, is flat. -/
@[instance]
theorem unit_isFlat (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}) :
    IsFlat (PresheafOfModules.unit (ringPresheaf 𝒪)) := by
  change CategoryTheory.MonoidalCategory.IsFlat
    (𝟙_ (PresheafOfModules (ringPresheaf 𝒪)))
  infer_instance

/-- Objectwise flat sections make a module presheaf flat. -/
@[stacks 03ES]
theorem isFlat_of_flat_obj
    {𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}}
    (ℱ : PresheafOfModules (ringPresheaf 𝒪))
    (hflat : ∀ U : C, Module.Flat (𝒪.obj (op U)) (ℱ.obj (op U))) :
    IsFlat ℱ := by
  letI : PreservesFiniteLimits (tensorRight ℱ) :=
    ⟨fun _ _ _ ↦ ⟨⟨fun hc ↦ ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _ (fun (U : Cᵒᵖ) ↦ by
      letI := hflat U.unop
      exact isLimitOfPreserves (tensorRight (show ModuleCat (𝒪.obj U) from ℱ.obj U))
        (isLimitOfPreserves (evaluation _ U) hc))⟩⟩⟩⟩
  refine ⟨?_, ?_⟩
  · exact (inferInstance : PreservesFiniteLimits (tensorRight ℱ))
  · exact PreservesColimitsOfSize.preservesFiniteColimits (tensorRight ℱ)

end PresheafOfModules
