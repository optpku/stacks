module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.ExtensionByZero.Derived
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Triangulated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.BaseChange.InverseImage
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Structure

/-!
# The explicit inverse of the derived extension-restriction unit

The inverse is obtained by localizing the degreewise inverse of the underived unit.
No invertibility or full-faithfulness certificate for the derived adjunction is used to
construct either map. This companion uses the existing restriction and extension owners.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.OpenSubspace.Restriction

/-- Reuse the exact restriction owner's finite-colimit proof. -/
theorem pullback_preservesFiniteColimits
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    PreservesFiniteColimits (moduleRestrictionToOpen X U) :=
  preservesFiniteColimits X U

/-- Reuse the exact restriction owner's additive structure. -/
theorem pullback_additive
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    (moduleRestrictionToOpen X U).Additive := additive X U

/-- Reuse the exact restriction owner's finite-limit proof. -/
theorem pullback_preservesFiniteLimits
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    PreservesFiniteLimits (moduleRestrictionToOpen X U) :=
  preservesFiniteLimits X U

/-- The exactness certificate belongs to the underived restriction owner. -/
theorem pullback_isExact
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    exactFunctor X.Modules (openSubspaceModuleCategory X U) (moduleRestrictionToOpen X U) :=
  isExact X U

/-- The composition comparison intertwines the actual derived restriction maps. -/
@[reassoc] theorem derivedCompIso_naturality
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U)
    {E F : ModuleDerived X} (α : E ⟶ F) :
    (derivedBetween X h).map ((moduleRestrictionToOpenDerived X U).map α) ≫
        (derivedCompIso X h).hom.app F =
      (derivedCompIso X h).hom.app E ≫ (moduleRestrictionToOpenDerived X W).map α :=
  (derivedCompIso X h).hom.naturality α

set_option backward.isDefEq.respectTransparency false in
/-- Direct restriction is conjugation of iterated restriction by its canonical comparison. -/
theorem derived_map_eq_iterated
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U)
    {E F : ModuleDerived X} (α : E ⟶ F) :
    (moduleRestrictionToOpenDerived X W).map α =
      (derivedCompIso X h).inv.app E ≫
        (derivedBetween X h).map ((moduleRestrictionToOpenDerived X U).map α) ≫
          (derivedCompIso X h).hom.app F := by
  rw [derivedCompIso_naturality, Iso.inv_hom_id_app_assoc]

/-- The nested-open comparison also intertwines morphisms, for three arbitrary opens. -/
@[reassoc] theorem derivedBetweenCompIso_naturality
    (X : RingedSpace.{u}) {T W U : Opens X.carrier} (hTW : T ≤ W) (hWU : W ≤ U)
    {E F : moduleDerivedOnOpen X U} (α : E ⟶ F) :
    (derivedBetween X hTW).map ((derivedBetween X hWU).map α) ≫
        (derivedBetweenCompIso X hTW hWU).hom.app F =
      (derivedBetweenCompIso X hTW hWU).hom.app E ≫
        (derivedBetween X (hTW.trans hWU)).map α :=
  (derivedBetweenCompIso X hTW hWU).hom.naturality α

/-- Restriction preserves perfectness; the comparison is the specified exact/total
pullback comparison, whose invertibility has already been proved by localization. -/
theorem derived_isPerfect (X : RingedSpace.{u}) (U : Opens X.carrier)
    (E : ModuleDerived X) (hE : ModuleDerived.IsPerfect E) :
    ModuleDerived.IsPerfect ((moduleRestrictionToOpenDerived X U).obj E) := by
  letI := derivedPullbackComparison_isIso X U
  exact (modulePullbackDerived_isPerfect (X.ofRestrict U.isOpenEmbedding) E hE).of_iso
    ((asIso (derivedPullbackComparison X U)).app E).symm

/-- Restriction preserves support on the inverse image of any subset. -/
theorem derived_isSupportedOn (X : RingedSpace.{u}) (U : Opens X.carrier)
    (E : ModuleDerived X) (T : Set X) (hE : ModuleDerived.IsSupportedOn E T) :
    ModuleDerived.IsSupportedOn ((moduleRestrictionToOpenDerived X U).obj E)
      ((X.ofRestrict U.isOpenEmbedding).hom.base ⁻¹' T) := by
  letI := derivedPullbackComparison_isIso X U
  exact (ModuleDerived.supportedOn (X := X.restrict U.isOpenEmbedding)
    ((X.ofRestrict U.isOpenEmbedding).hom.base ⁻¹' T)).prop_of_iso
      ((asIso (derivedPullbackComparison X U)).app E).symm
      (ClosedSubset.InverseImage.derivedPullback_supported
        (X.ofRestrict U.isOpenEmbedding) E T hE)

/-- Every integral shift of a perfect derived module is perfect. -/
theorem shift_isPerfect (X : RingedSpace.{u}) (E : ModuleDerived X)
    (hE : ModuleDerived.IsPerfect E) (m : ℤ) :
    ModuleDerived.IsPerfect (E⟦m⟧) :=
  (ModuleDerived.perfect (X := X)).le_shift m E hE

/-- Shifts preserve support in an arbitrary subset, with no closedness hypothesis. -/
theorem shift_isSupportedOn (X : RingedSpace.{u}) (E : ModuleDerived X)
    (T : Set X) (hE : ModuleDerived.IsSupportedOn E T) (m : ℤ) :
    ModuleDerived.IsSupportedOn (E⟦m⟧) T :=
  (ModuleDerived.supportedOn (X := X) T).le_shift m E hE

end AlgebraicGeometry.RingedSpace.OpenSubspace.Restriction

namespace AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero

variable (X : RingedSpace.{u}) (U : Opens X.carrier)
  [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
    (forget₂ CommRingCat RingCat.{u})]

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise unit isomorphism, whose inverse in degree `n` is `unitInv`. -/
def cochainUnitIso :
    𝟭 (CochainComplex (openSubspaceModuleCategory X U) ℤ) ≅
      (moduleExtensionByZeroFromOpen X U).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (moduleRestrictionToOpen X U).mapHomologicalComplex (ComplexShape.up ℤ) := by
  letI := OpenSubspace.Restriction.additive X U
  refine NatIso.ofComponents (fun K ↦
    HomologicalComplex.Hom.isoOfComponents (fun n ↦ unitIso X U (K.X n))
      (fun i j _ ↦ ((adjunction X U).unit.naturality (K.d i j)).symm)) ?_
  intro K L f
  apply HomologicalComplex.hom_ext
  intro n
  exact (adjunction X U).unit.naturality (f.f n)

/-- The inverse map in each degree is the specified underived unit inverse. -/
@[simp] theorem cochainUnitIso_inv_app_f
    (K : CochainComplex (openSubspaceModuleCategory X U) ℤ) (n : ℤ) :
    ((cochainUnitIso X U).inv.app K).f n = unitInv X U (K.X n) := rfl

/-- The forward complex map is the unit of the degreewise adjunction. -/
theorem cochainUnitIso_hom :
    (cochainUnitIso X U).hom =
      (Adjunction.mapHomologicalComplexAdjunction
        (adjunction X U) (ComplexShape.up ℤ)).unit := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Localize the specified maps of the complex unit. -/
def localizedUnitIso :
    𝟭 (moduleDerivedOnOpen X U) ≅
      moduleExtensionByZeroFromOpenDerived X U ⋙ moduleRestrictionToOpenDerived X U := by
  letI := OpenSubspace.Restriction.additive X U
  let L := (moduleExtensionByZeroFromOpen X U).mapHomologicalComplex (ComplexShape.up ℤ)
  let R := (moduleRestrictionToOpen X U).mapHomologicalComplex (ComplexShape.up ℤ)
  let Q : CochainComplex (openSubspaceModuleCategory X U) ℤ ⥤
      moduleDerivedOnOpen X U := DerivedCategory.Q
  letI : CatCommSq R DerivedCategory.Q Q (moduleRestrictionToOpenDerived X U) :=
    ⟨(OpenSubspace.Restriction.exact X U).obj.mapDerivedCategoryFactors.symm⟩
  letI : Localization.Lifting Q
      (HomologicalComplex.quasiIso (openSubspaceModuleCategory X U) (ComplexShape.up ℤ))
      ((L ⋙ R) ⋙ Q)
      (moduleExtensionByZeroFromOpenDerived X U ⋙ moduleRestrictionToOpenDerived X U) :=
    ⟨(CatCommSq.hComp L R Q DerivedCategory.Q Q
      (moduleExtensionByZeroFromOpenDerived X U)
      (moduleRestrictionToOpenDerived X U)).iso.symm⟩
  exact Localization.liftNatIso Q
    (HomologicalComplex.quasiIso (openSubspaceModuleCategory X U) (ComplexShape.up ℤ))
    Q ((L ⋙ R) ⋙ Q) (𝟭 _) _
    (Q.leftUnitor.symm ≪≫ Functor.isoWhiskerRight (cochainUnitIso X U) Q)

set_option backward.isDefEq.respectTransparency false in
/-- The localized forward map is the specified derived adjunction unit. -/
theorem localizedUnitIso_hom :
    (localizedUnitIso X U).hom = (derivedAdjunction X U).unit := by
  letI := OpenSubspace.Restriction.additive X U
  dsimp only [localizedUnitIso, Localization.liftNatIso, derivedAdjunction,
    Adjunction.mapDerivedCategory, Adjunction.localization,
    Adjunction.mkOfUnitCounit, Adjunction.Localization.ε]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.leftUnitor,
    Functor.isoWhiskerRight_hom, cochainUnitIso_hom]
  rfl

/-- The derived unit with its inverse obtained from the localized degreewise formula. -/
def derivedUnitIso :
    𝟭 (moduleDerivedOnOpen X U) ≅
      moduleExtensionByZeroFromOpenDerived X U ⋙ moduleRestrictionToOpenDerived X U where
  hom := (derivedAdjunction X U).unit
  inv := (localizedUnitIso X U).inv
  hom_inv_id := by rw [← localizedUnitIso_hom]; exact (localizedUnitIso X U).hom_inv_id
  inv_hom_id := by rw [← localizedUnitIso_hom]; exact (localizedUnitIso X U).inv_hom_id

/-- The forward map is the original unit, without any change of adjunction. -/
@[simp] theorem derivedUnitIso_hom :
    (derivedUnitIso X U).hom = (derivedAdjunction X U).unit := rfl

/-- The inverse is the localization of the explicit degreewise inverse. -/
@[simp] theorem derivedUnitIso_inv :
    (derivedUnitIso X U).inv = (localizedUnitIso X U).inv := rfl

end AlgebraicGeometry.RingedSpace.OpenSubspace.ExtensionByZero
