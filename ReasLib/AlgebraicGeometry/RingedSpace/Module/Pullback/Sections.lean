module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections

/-!
# Pullback of module sections on ringed spaces

The pullback of a global section is induced by the unit of the canonical pullback-pushforward
adjunction. This construction is available for every morphism of ringed spaces and does not
require finality of the map on opens.
-/

@[expose] public section

open CategoryTheory
open Opposite
open TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

variable {X Y : RingedSpace.{u}}

/-- The additive map on top-open values induced by the unit `F ⟶ f_* f^* F` of the canonical
module pullback-pushforward adjunction. -/
noncomputable abbrev globalSectionsPullback (f : X ⟶ Y) (F : Y.Modules) :
    RingedSpace.moduleGlobalSections F ⟶
      RingedSpace.moduleGlobalSections ((pullback f).obj F) :=
  RingedSpace.Modules.Hom.app ((pullbackPushforwardAdjunction f).unit.app F) ⊤

/-- Pullback of a compatible global section along a morphism of ringed spaces. -/
@[stacks 0H78 "pullback of module sections"]
noncomputable def pullbackSections (f : X ⟶ Y) {F : Y.Modules} (s : F.sections) :
    ((pullback f).obj F).sections :=
  RingedSpace.sectionFromTop ((pullback f).obj F)
    ((globalSectionsPullback f F).hom (s.1 (op ⊤)))

/-- Evaluating a pulled-back section at the top open gives the adjunction-unit map on top-open
values. -/
@[simp]
theorem pullbackSections_apply_top (f : X ⟶ Y) {F : Y.Modules} (s : F.sections) :
    (pullbackSections f s).1 (op ⊤) =
      (globalSectionsPullback f F).hom (s.1 (op ⊤)) := by
  exact RingedSpace.sectionFromTop_eval_top _ _

/-- Pullback of sections is natural in the module sheaf. -/
theorem pullbackSections_naturality
    (f : X ⟶ Y) {F G : Y.Modules} (φ : F ⟶ G) (s : F.sections) :
    SheafOfModules.sectionsMap ((pullback f).map φ) (pullbackSections f s) =
      pullbackSections f (SheafOfModules.sectionsMap φ s) := by
  unfold pullbackSections
  rw [RingedSpace.sectionsMap_sectionFromTop]
  congr 1
  exact congrArg (fun k ↦ k.val.app (op ⊤) (s.1 (op ⊤)))
    ((pullbackPushforwardAdjunction f).unit.naturality φ).symm

/-- The value of an actual pulled-back global section on any open is obtained by
restricting its adjunction-unit value on the top open. -/
@[simp]
theorem pullbackSections_apply (f : X ⟶ Y) {F : Y.Modules} (s : F.sections)
    (U : (Opens X)ᵒᵖ) :
    (pullbackSections f s).1 U =
      ((pullback f).obj F).val.map (RingedSpace.topOpenRestriction U)
        ((globalSectionsPullback f F).hom (s.1 (op ⊤))) := rfl

/-- On the inverse image of an open, pullback of a compatible global section is
computed by the actual adjunction unit on that open. -/
theorem pullbackSections_apply_preimage (f : X ⟶ Y) {F : Y.Modules}
    (s : F.sections) (V : Opens Y) :
    (pullbackSections f s).1 (op (RingedSpace.preimageOpen f V)) =
      ((pullbackPushforwardAdjunction f).unit.app F).val.app (op V) (s.1 (op V)) := by
  rw [pullbackSections_apply]
  have h := PresheafOfModules.naturality_apply
    ((pullbackPushforwardAdjunction f).unit.app F).val
    (RingedSpace.topOpenRestriction (op V)) (s.1 (op ⊤))
  exact h.symm.trans (congrArg
    (fun z ↦ ((pullbackPushforwardAdjunction f).unit.app F).val.app (op V) z)
    (PresheafOfModules.sections_property s (RingedSpace.topOpenRestriction (op V))))

/-- The actual top-open pullback map is natural in the module. -/
theorem globalSectionsPullback_naturality (f : X ⟶ Y) {F G : Y.Modules}
    (φ : F ⟶ G) (s : F.val.obj (op ⊤)) :
    ((pullback f).map φ).val.app (op ⊤) ((globalSectionsPullback f F).hom s) =
      (globalSectionsPullback f G).hom (φ.val.app (op ⊤) s) := by
  exact congrArg (fun k ↦ k.val.app (op ⊤) s)
    ((pullbackPushforwardAdjunction f).unit.naturality φ).symm

end AlgebraicGeometry.RingedSpace.Hom
