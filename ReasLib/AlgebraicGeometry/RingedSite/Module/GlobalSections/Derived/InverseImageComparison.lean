module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived sections of module inverse image

This file owns the canonical natural derived-sections comparison for the continuous presentation
of module inverse image.  It deliberately uses `RingedSite.Cocontinuous.moduleInverseImage` instead
of manufacturing a bundled morphism of ringed sites.
-/

@[expose] public section

open CategoryTheory ComplexShape

-- Pin the derived-category model already used by ModuleDerived and moduleLocalization.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory

noncomputable section

universe z uC vC uD vD w

namespace RingedSite.Cocontinuous.moduleInverseImage

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

open RingedSite.Hom.ModuleSections.Underlying

/-- Evaluation of inverse image is evaluation at the image object.  Both directions are
identity maps on the underlying additive groups. -/
def sectionsUnderivedIso
    (f : C ⥤ D) [f.IsContinuous J K] (R : Sheaf K RingCat.{w}) (U : C) :
    sections.{z} (target (K := K) R) (f.obj U) ≅
      RingedSite.Cocontinuous.moduleInverseImage (J := J) (K := K) f R ⋙
        sections.{z} (source (J := J) (K := K) f R) U :=
  Iso.refl _

/-- The evaluation identification on homotopy categories, followed by additive localization. -/
def sectionsHomotopyIso
    (f : C ⥤ D) [f.IsContinuous J K] (R : Sheaf K RingCat.{w}) (U : C) :
    sectionsToDerived.{z} (target (K := K) R) (f.obj U) ≅
      (RingedSite.Cocontinuous.moduleInverseImage (J := J) (K := K) f R).mapHomotopyCategory (up ℤ) ⋙
        sectionsToDerived.{z} (source (J := J) (K := K) f R) U :=
  Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso
        (sectionsUnderivedIso (J := J) (K := K) f R U).symm (up ℤ)).symm
      (DerivedCategory.Qh : HomotopyCategory AddCommGrpCat.{z} (up ℤ) ⥤
        DerivedCategory AddCommGrpCat.{z}) ≪≫
    Functor.associator _ _ _

section Derived

variable (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
    (R : Sheaf K RingCat.{w}) (U : C)
    [UnivLE.{max uC vC, z}] [UnivLE.{max uD vD, z}]
    [Functor.HasRightDerivedFunctor
      (sectionsToDerived.{z} (source (J := J) (K := K) f R) U)
      (RingedSite.Hom.ModuleQis.{z} (source (J := J) (K := K) f R))]
    [Functor.HasRightDerivedFunctor
      (sectionsToDerived.{z} (target (K := K) R) (f.obj U))
      (RingedSite.Hom.ModuleQis.{z} (target (K := K) R))]

/-- The two-stage unit: identify evaluation, derive sections on the source, then use the
canonical localization comparison for the exact inverse-image functor. -/
def sectionsComparisonUnit :
    sectionsToDerived.{z} (target (K := K) R) (f.obj U) ⟶
      RingedSite.Hom.moduleLocalization.{z} (target (K := K) R) ⋙
        (derived (J := J) (K := K) f R ⋙
          sectionsDerived.{z} (source (J := J) (K := K) f R) U) :=
  (sectionsHomotopyIso (J := J) (K := K) f R U).hom ≫
    Functor.RightDerived.Composition.iteratedUnit
      (exactFunctor (J := J) (K := K) f R).obj.mapDerivedCategoryFactorsh.inv
      ((sectionsToDerived.{z} (source (J := J) (K := K) f R) U).totalRightDerivedUnit
          (RingedSite.Hom.moduleLocalization.{z} (source (J := J) (K := K) f R))
          (RingedSite.Hom.ModuleQis.{z} (source (J := J) (K := K) f R)))

/-- The canonical comparison `RΓ(f(U), -) ⟶ RΓ(U, g* -)`.  This is the right-derived
composition comparison, with its source transported through `sectionsHomotopyIso`.
Its construction requires no preservation of injective objects. -/
def sectionsComparison :
    sectionsDerived.{z} (target (K := K) R) (f.obj U) ⟶
      derived (J := J) (K := K) f R ⋙
        sectionsDerived.{z} (source (J := J) (K := K) f R) U :=
  (sectionsDerived.{z} (target (K := K) R) (f.obj U)).rightDerivedDesc
    ((sectionsToDerived.{z} (target (K := K) R) (f.obj U)).totalRightDerivedUnit
      (RingedSite.Hom.moduleLocalization.{z} (target (K := K) R))
      (RingedSite.Hom.ModuleQis.{z} (target (K := K) R)))
    (RingedSite.Hom.ModuleQis.{z} (target (K := K) R)) _
    (sectionsComparisonUnit (J := J) (K := K) f R U)

/-- The universal-property equation specifying the canonical comparison. -/
@[reassoc (attr := simp)]
theorem sectionsComparison_fac :
    (sectionsToDerived.{z} (target (K := K) R) (f.obj U)).totalRightDerivedUnit
        (RingedSite.Hom.moduleLocalization.{z} (target (K := K) R))
        (RingedSite.Hom.ModuleQis.{z} (target (K := K) R)) ≫
      Functor.whiskerLeft (RingedSite.Hom.moduleLocalization.{z} (target (K := K) R))
        (sectionsComparison (J := J) (K := K) f R U) =
      sectionsComparisonUnit (J := J) (K := K) f R U := by
  apply Functor.rightDerived_fac

/-- Stacks 0DD8 (2): the canonical natural comparison is invertible, for unbounded derived
modules as well as bounded below ones. -/
@[stacks 0DD8 "canonical module inverse image and sections"]
theorem sectionsComparison_isIso :
    IsIso (sectionsComparison (J := J) (K := K) f R U) := sorry

/-- The natural isomorphism is specified by its canonical forward map.  This Prop-valued
form records naturality without choosing inverse data from the outstanding invertibility proof. -/
theorem sectionsNatIso :
    ∃ e : sectionsDerived.{z} (target (K := K) R) (f.obj U) ≅
        derived (J := J) (K := K) f R ⋙
          sectionsDerived.{z} (source (J := J) (K := K) f R) U,
      e.hom = sectionsComparison (J := J) (K := K) f R U := by
  obtain ⟨i, hi, hi'⟩ := (sectionsComparison_isIso (J := J) (K := K) f R U).out
  exact ⟨⟨sectionsComparison (J := J) (K := K) f R U, i, hi, hi'⟩, rfl⟩

/-- Stacks 0DD8 (2), objectwise compatibility view of the canonical natural comparison. -/
@[stacks 0DD8 "module inverse image and sections"]
theorem sectionsIso
    (M : RingedSite.Hom.ModuleDerived.{z} (target (K := K) R)) :
    IsIsomorphic
      ((sectionsDerived.{z} (source (J := J) (K := K) f R) U).obj
        ((derived (J := J) (K := K) f R).obj M))
      ((sectionsDerived.{z} (target (K := K) R) (f.obj U)).obj M) := by
  obtain ⟨e, _⟩ := sectionsNatIso (J := J) (K := K) f R U
  exact ⟨(e.app M).symm⟩

end Derived

end RingedSite.Cocontinuous.moduleInverseImage
