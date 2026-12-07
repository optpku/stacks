module

public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Truncation.Naturality.Total.Compatibility
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Truncation.Naturality.Total.Abutment
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Realization.Total.Abutment
import Mathlib.Tactic.CrossRefAttribute

/-!
# Compatibility of generic and truncation total abutments

The neutral and truncation total realizations have the same abutment source. Their targets are
identified by the fixed localization comparison of the selected representative, independently
of either spectral-sequence abutment comparison.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe wA wB vA vB uA uB

namespace CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Truncation.Realization.Total

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive] [F.PreservesMonomorphisms]
  [Functor.RightDerived.KInjective.HasDerived F] [HasInjectiveResolutions A]

/-- Naturality of the identity-valued source comparison for total truncation abutments. -/
@[reassoc, stacks 0BKM "naturality of the generic source comparison for total truncation abutments"]
theorem genericFunctor_abutmentSourceIso_naturality (n : ℤ)
    {S T : Realization.Total F} (m : S ⟶ T) :
    (genericFunctor F ⋙
          RightDerived.SpectralSequence.Realization.Total.abutmentSource F n).map m ≫
        (Iso.refl _).hom =
      (Iso.refl _).hom ≫ (abutmentSource F n).map m := by
  simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  rfl

/-- The generic abutment source after the truncation-to-generic functor is the specialized source. -/
@[stacks 0BKM "generic source comparison for total truncation abutments"]
noncomputable def genericFunctor_abutmentSourceIso (n : ℤ) :
    genericFunctor F ⋙
        RightDerived.SpectralSequence.Realization.Total.abutmentSource F n ≅
      abutmentSource F n :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun m => genericFunctor_abutmentSourceIso_naturality F n m)

/-- The fixed representative comparison is natural because total morphisms carry a lift
whose localization is the base morphism. -/
theorem representativeTargetIso_naturality (n : ℤ)
    {S T : Realization.Total F} (m : S ⟶ T) :
    (genericFunctor F ⋙
          RightDerived.SpectralSequence.Realization.Total.abutmentTarget F n).map m ≫
        (representativeTargetIso F T.base n).hom =
      (representativeTargetIso F S.base n).hom ≫ (abutmentTarget F n).map m := by
  let H := Functor.RightDerived.Homotopy.cohomologyFunctor F n
  change H.map (DerivedCategory.Q.map m.displayed.lift.hom) ≫
      H.map (DerivedCategory.Q.objObjPreimageIso T.base).hom =
    H.map (DerivedCategory.Q.objObjPreimageIso S.base).hom ≫ H.map m.base
  rw [m.displayed.lift.comm]
  simp only [← H.map_comp]
  congr 1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The generic cochain-level target is compared with the derived-category target by
localizing the selected representative, without using either abutment identification. -/
@[stacks 0BKM "generic target comparison for total truncation abutments"]
noncomputable def genericFunctor_abutmentTargetIso (n : ℤ) :
    genericFunctor F ⋙
        RightDerived.SpectralSequence.Realization.Total.abutmentTarget F n ≅
      abutmentTarget F n :=
  NatIso.ofComponents (fun S => representativeTargetIso F S.base n)
    (fun m => representativeTargetIso_naturality F n m)

/-- A component of the generic-to-truncation abutment source comparison. -/
@[simp, stacks 0BKM "component of the generic source comparison for total truncation abutments"]
theorem genericFunctor_abutmentSourceIso_app (n : ℤ) (S : Realization.Total F) :
    (genericFunctor_abutmentSourceIso F n).app S = Iso.refl _ := by
  rfl

/-- A component of the generic-to-truncation abutment target comparison. -/
@[simp, stacks 0BKM "component of the generic target comparison for total truncation abutments"]
theorem genericFunctor_abutmentTargetIso_app (n : ℤ) (S : Realization.Total F) :
    (genericFunctor_abutmentTargetIso F n).app S =
      (S.obj.original.targetIso n).symm ≪≫ S.obj.targetIso n := by
  change representativeTargetIso F S.base n =
    (S.obj.original.targetIso n).symm ≪≫
      (S.obj.original.targetIso n ≪≫ representativeTargetIso F S.base n)
  simp only [Iso.symm_self_id_assoc]

/-- The forward component of the generic-to-truncation abutment target comparison. -/
@[simp, stacks 0BKM "forward generic target comparison for total truncation abutments"]
theorem genericFunctor_abutmentTargetIso_hom_app (n : ℤ) (S : Realization.Total F) :
    (genericFunctor_abutmentTargetIso F n).hom.app S =
      (S.obj.original.targetIso n).inv ≫ (S.obj.targetIso n).hom := by
  exact congrArg Iso.hom (genericFunctor_abutmentTargetIso_app F n S)

/-- The inverse component of the generic-to-truncation abutment target comparison. -/
@[simp, stacks 0BKM "inverse generic target comparison for total truncation abutments"]
theorem genericFunctor_abutmentTargetIso_inv_app (n : ℤ) (S : Realization.Total F) :
    (genericFunctor_abutmentTargetIso F n).inv.app S =
      (S.obj.targetIso n).inv ≫ (S.obj.original.targetIso n).hom := by
  exact congrArg Iso.inv (genericFunctor_abutmentTargetIso_app F n S)

/-- Naturality of the forward generic-to-truncation abutment target comparison. -/
@[reassoc, stacks 0BKM
  "naturality of the forward generic target comparison for total truncation abutments"]
theorem genericFunctor_abutmentTargetIso_hom_naturality (n : ℤ)
    {S T : Realization.Total F} (m : S ⟶ T) :
    (genericFunctor F ⋙
          RightDerived.SpectralSequence.Realization.Total.abutmentTarget F n).map m ≫
        (genericFunctor_abutmentTargetIso F n).hom.app T =
      (genericFunctor_abutmentTargetIso F n).hom.app S ≫
        (abutmentTarget F n).map m := by
  exact (genericFunctor_abutmentTargetIso F n).hom.naturality m

/-- Naturality of the inverse generic-to-truncation abutment target comparison. -/
@[reassoc, stacks 0BKM
  "naturality of the inverse generic target comparison for total truncation abutments"]
theorem genericFunctor_abutmentTargetIso_inv_naturality (n : ℤ)
    {S T : Realization.Total F} (m : S ⟶ T) :
    (abutmentTarget F n).map m ≫
        (genericFunctor_abutmentTargetIso F n).inv.app T =
      (genericFunctor_abutmentTargetIso F n).inv.app S ≫
        (genericFunctor F ⋙
          RightDerived.SpectralSequence.Realization.Total.abutmentTarget F n).map m := by
  exact (genericFunctor_abutmentTargetIso F n).inv.naturality m

/-- Conjugating the specialized truncation abutment target map recovers the generic target map. -/
@[reassoc, stacks 0BKM "generic target-map computation for total truncation abutments"]
theorem genericFunctor_abutmentTargetIso_source_map (n : ℤ)
    {S T : Realization.Total F} (m : S ⟶ T) :
    (genericFunctor_abutmentTargetIso F n).hom.app S ≫
        (abutmentTarget F n).map m ≫
        (genericFunctor_abutmentTargetIso F n).inv.app T =
      (genericFunctor F ⋙
        RightDerived.SpectralSequence.Realization.Total.abutmentTarget F n).map m := by
  exact NatIso.naturality_2 (genericFunctor_abutmentTargetIso F n) m

/-- Conjugating the generic abutment target map recovers the specialized truncation target map. -/
@[reassoc, stacks 0BKM "specialized target-map computation for total truncation abutments"]
theorem genericFunctor_abutmentTargetIso_target_map (n : ℤ)
    {S T : Realization.Total F} (m : S ⟶ T) :
    (genericFunctor_abutmentTargetIso F n).inv.app S ≫
        (genericFunctor F ⋙
          RightDerived.SpectralSequence.Realization.Total.abutmentTarget F n).map m ≫
        (genericFunctor_abutmentTargetIso F n).hom.app T =
      (abutmentTarget F n).map m := by
  exact NatIso.naturality_1 (genericFunctor_abutmentTargetIso F n) m

/-- The generic and truncation abutment comparisons form a compatible square. -/
@[stacks 0BKM "compatibility of generic and truncation total abutments"]
theorem abutmentComparison_compat (n : ℤ) :
    Functor.isoWhiskerLeft (genericFunctor F)
          (RightDerived.SpectralSequence.Realization.Total.abutmentComparison F n) ≪≫
        genericFunctor_abutmentTargetIso F n =
      genericFunctor_abutmentSourceIso F n ≪≫ abutmentComparison F n := by
  apply Iso.ext
  ext S
  change (S.obj.original.targetIso n).hom ≫
      (representativeTargetIso F S.base n).hom =
    (Iso.refl _).hom ≫ (S.obj.targetIso n).hom
  simp only [Iso.refl_hom, Category.id_comp]
  rfl

end CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Truncation.Realization.Total
