module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Derived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallToBig
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Module.Derived

/-!
# Derived comparison of big and small étale direct images of algebraic spaces

Restriction from `(Spaces/Y)_étale` to the small étale sites identifies the
unbounded derived direct images, including after mixed small/big restriction
along a fibre-product square.
-/

@[expose] public section

open CategoryTheory
open RingedSite.Hom
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open AlgebraicGeometry.AlgebraicSpace.Etale.Derived
open AlgebraicGeometry.AlgebraicSpace.Etale.Module.Derived

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale.Derived

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- The canonical underived comparison (0DG9), using the site square and the
unit of restriction/extension on the small scheme charts. No inverse is selected. -/
def directImageRestrictUnderived (f : Y ⟶ X)
    [∀ P : (Over Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (Over.map f).op.HasPointwiseRightKanExtension P] :
    (Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
        (overEtaleTopology Y) (overEtaleTopology X) ⋙ inverseImage (𝟙 X) ⟶
      inverseImage (𝟙 Y) ⋙ sheafPushforwardAbelian f := by
  have hid (Z : AlgebraicSpace S) :
      relocalizationFunctor (𝟙 Z) = smallEtaleToBig Z := by
    simp [relocalizationFunctor, smallEtaleToBig, Over.mapId_eq, Functor.comp_id]
  let e (Z : AlgebraicSpace S) :=
    Functor.sheafPushforwardContinuousIso (eqToIso (hid Z)) AddCommGrpCat.{u + 1}
      (smallEtaleTopology Z) (overEtaleTopology Z)
  exact
    (Functor.isoWhiskerLeft
      ((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
        (overEtaleTopology Y) (overEtaleTopology X)) (e X)).hom ≫
    (Functor.isoWhiskerRight
      (etaleTopology.overMapPushforwardIsoCocontinuous AddCommGrpCat.{u + 1} f).symm
      (restrictToSmallEtaleAbelian X)).hom ≫
    (pushforwardRestrictIsoAbelian f).hom ≫
    Functor.whiskerRight
      (Functor.whiskerLeft
        ((spacesEtaleToBig Y).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (spacesEtaleTopology Y) (overEtaleTopology Y))
        ((smallEtaleToSpaces Y).sheafAdjunctionCocontinuous AddCommGrpCat.{u + 1}
          (smallEtaleTopology Y) (spacesEtaleTopology Y)).unit)
      ((etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (smallEtaleTopology X) (spacesEtaleTopology Y)) ≫
    (Functor.isoWhiskerRight (e Y).symm (sheafPushforwardAbelian f)).hom

/-- There is a unique natural derived comparison induced by 0DG9, and it is invertible.
The displayed equation identifies it using the actual cochain-level derived units;
thus it specifies a single comparison for every complex and every morphism.
This is a proposition: no data are chosen from the deferred proof. -/
theorem directImageRestrict_comparison (f : Y ⟶ X)
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1})]
    [(sheafPushforwardAbelian f).Additive]
    [∀ P : (Over Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (Over.map f).op.HasPointwiseRightKanExtension P]
    : ∃! τ : bigDirectImage f ⋙ relocalization (𝟙 X) ⟶
        relocalization (𝟙 Y) ⋙ directImage f,
      IsIso τ ∧ ∀ K : CochainComplex
          (Sheaf (overEtaleTopology Y) AddCommGrpCat.{u + 1}) ℤ,
        (relocalization (𝟙 X)).map
            ((Adjunction.Derived.KInjective.rightUnit
              ((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
                (overEtaleTopology Y) (overEtaleTopology X))).app K) ≫
          τ.app (DerivedCategory.Q.obj K) =
        ((inverseImage (𝟙 X)).mapDerivedCategoryFactors.hom.app
          ((((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
            (overEtaleTopology Y) (overEtaleTopology X)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj K)) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso
              (Iso.refl (((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
                (overEtaleTopology Y) (overEtaleTopology X)) ⋙ inverseImage (𝟙 X)))
              (ComplexShape.up ℤ)).hom.app K ≫
            (NatTrans.mapHomologicalComplex (directImageRestrictUnderived f)
              (ComplexShape.up ℤ)).app K ≫
            (Functor.mapHomologicalComplexCompIso
              (Iso.refl (inverseImage (𝟙 Y) ⋙ sheafPushforwardAbelian f))
              (ComplexShape.up ℤ)).inv.app K) ≫
        (Adjunction.Derived.KInjective.rightUnit (sheafPushforwardAbelian f)).app
          (((inverseImage (𝟙 Y)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        (directImage f).map ((inverseImage (𝟙 Y)).mapDerivedCategoryFactors.inv.app K) := by
  sorry

/-- The cochain source used for the explicit derived comparison. -/
def directImageRestrictComparisonSource (f : Y ⟶ X)
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1})]
    [(sheafPushforwardAbelian f).Additive]
    [∀ P : (Over Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (Over.map f).op.HasPointwiseRightKanExtension P] :
    CochainComplex (Sheaf (overEtaleTopology Y) AddCommGrpCat.{u + 1}) ℤ ⥤
      DerivedCategory (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) :=
  ((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
    (overEtaleTopology Y) (overEtaleTopology X)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    (DerivedCategory.Q : CochainComplex
      (Sheaf (overEtaleTopology X) AddCommGrpCat.{u + 1}) ℤ ⥤ _) ⋙ relocalization (𝟙 X)

/-- The cochain target used for the explicit derived comparison. -/
def directImageRestrictComparisonTarget (f : Y ⟶ X)
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1})]
    [(sheafPushforwardAbelian f).Additive]
    [∀ P : (Over Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (Over.map f).op.HasPointwiseRightKanExtension P] :
    CochainComplex (Sheaf (overEtaleTopology Y) AddCommGrpCat.{u + 1}) ℤ ⥤
      DerivedCategory (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) :=
  (DerivedCategory.Q : CochainComplex
      (Sheaf (overEtaleTopology Y) AddCommGrpCat.{u + 1}) ℤ ⥤ _) ⋙
    (relocalization (𝟙 Y) ⋙ directImage f)

/-- The cochain comparison, composed from natural transformations induced by 0DG9. -/
def directImageRestrictComparisonCochain (f : Y ⟶ X)
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1})]
    [(sheafPushforwardAbelian f).Additive]
    [∀ P : (Over Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (Over.map f).op.HasPointwiseRightKanExtension P] :
    directImageRestrictComparisonSource f ⟶ directImageRestrictComparisonTarget f :=
  Functor.whiskerLeft
      (((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
        (overEtaleTopology Y) (overEtaleTopology X)).mapHomologicalComplex
          (ComplexShape.up ℤ))
      (inverseImage (𝟙 X)).mapDerivedCategoryFactors.hom ≫
    Functor.whiskerRight
      ((Functor.mapHomologicalComplexCompIso
          (Iso.refl (((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
            (overEtaleTopology Y) (overEtaleTopology X)) ⋙ inverseImage (𝟙 X)))
          (ComplexShape.up ℤ)).hom ≫
        NatTrans.mapHomologicalComplex (directImageRestrictUnderived f) (ComplexShape.up ℤ) ≫
        (Functor.mapHomologicalComplexCompIso
          (Iso.refl (inverseImage (𝟙 Y) ⋙ sheafPushforwardAbelian f))
          (ComplexShape.up ℤ)).inv)
      DerivedCategory.Q ≫
    Functor.whiskerLeft
      ((inverseImage (𝟙 Y)).mapHomologicalComplex (ComplexShape.up ℤ))
      (Adjunction.Derived.KInjective.rightUnit (sheafPushforwardAbelian f)) ≫
    Functor.whiskerRight (inverseImage (𝟙 Y)).mapDerivedCategoryFactors.inv (directImage f)

/-- The component of the comparison cochain map, written using the underived 0DG9 map. -/
def directImageRestrictComparisonCochainApp (f : Y ⟶ X)
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1})]
    [(sheafPushforwardAbelian f).Additive]
    [∀ P : (Over Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (Over.map f).op.HasPointwiseRightKanExtension P]
    (K : CochainComplex (Sheaf (overEtaleTopology Y) AddCommGrpCat.{u + 1}) ℤ) :
    (directImageRestrictComparisonSource f).obj K ⟶
      (directImageRestrictComparisonTarget f).obj K :=
  ((inverseImage (𝟙 X)).mapDerivedCategoryFactors.hom.app
      ((((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
        (overEtaleTopology Y) (overEtaleTopology X)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)) ≫
    DerivedCategory.Q.map
      ((Functor.mapHomologicalComplexCompIso
          (Iso.refl (((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
            (overEtaleTopology Y) (overEtaleTopology X)) ⋙ inverseImage (𝟙 X)))
          (ComplexShape.up ℤ)).hom.app K ≫
        (NatTrans.mapHomologicalComplex (directImageRestrictUnderived f)
          (ComplexShape.up ℤ)).app K ≫
        (Functor.mapHomologicalComplexCompIso
          (Iso.refl (inverseImage (𝟙 Y) ⋙ sheafPushforwardAbelian f))
          (ComplexShape.up ℤ)).inv.app K) ≫
    (Adjunction.Derived.KInjective.rightUnit (sheafPushforwardAbelian f)).app
      (((inverseImage (𝟙 Y)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
    (directImage f).map ((inverseImage (𝟙 Y)).mapDerivedCategoryFactors.inv.app K)

/-- Naturality of the explicit cochain comparison. -/
theorem directImageRestrictComparisonCochain_naturality (f : Y ⟶ X)
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1})]
    [(sheafPushforwardAbelian f).Additive]
    [∀ P : (Over Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (Over.map f).op.HasPointwiseRightKanExtension P]
    {K L : CochainComplex (Sheaf (overEtaleTopology Y) AddCommGrpCat.{u + 1}) ℤ}
    (g : K ⟶ L) :
    (directImageRestrictComparisonSource f).map g ≫
        directImageRestrictComparisonCochainApp f L =
      directImageRestrictComparisonCochainApp f K ≫
        (directImageRestrictComparisonTarget f).map g := by
  exact (directImageRestrictComparisonCochain f).naturality g

/-- The K-injective unit after exact relocalization. -/
def directImageRestrictSourceUnit (f : Y ⟶ X)
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1})]
    [(sheafPushforwardAbelian f).Additive]
    [∀ P : (Over Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (Over.map f).op.HasPointwiseRightKanExtension P] :
    (directImageRestrictComparisonSource f) ⟶
      ((DerivedCategory.Q : CochainComplex
        (Sheaf (overEtaleTopology Y) AddCommGrpCat.{u + 1}) ℤ ⥤ _) ⋙
        (bigDirectImage f ⋙ relocalization (𝟙 X))) :=
  Functor.whiskerRight
      (Adjunction.Derived.KInjective.rightUnit
        ((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
          (overEtaleTopology Y) (overEtaleTopology X)))
      (relocalization (𝟙 X)) ≫
    (Functor.associator _ _ _).hom

section ExplicitComparison

open CategoryTheory.Limits

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C] [IsGrothendieckAbelian A]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  (R : A ⥤ B) [R.Additive]

/-- The specified model extension map to the library's native right-derived owner. -/
def directImageRestrictNativeModelHom :
    Functor.KInjectiveModel.derived R ⟶ Adjunction.Derived.KInjective.right R :=
  Functor.KInjectiveModel.extensionDesc R (Adjunction.Derived.KInjective.right R)
    (Adjunction.Derived.KInjective.rightUnit R)

theorem directImageRestrictNativeModelHom_isIso :
    IsIso (directImageRestrictNativeModelHom R) := by
  letI := Adjunction.Derived.KInjective.right_isRightDerived R
  letI := Functor.IsRightDerivedFunctor.isLeftKanExtension
    (Functor.KInjectiveModel.derived R) (Functor.KInjectiveModel.unit R)
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
  have hNative := Functor.IsRightDerivedFunctor.isLeftKanExtension
    (Adjunction.Derived.KInjective.right R) (Adjunction.Derived.KInjective.rightUnit R)
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
  exact (Functor.isLeftKanExtension_iff_isIso (directImageRestrictNativeModelHom R)
    (Functor.KInjectiveModel.unit R) (Adjunction.Derived.KInjective.rightUnit R)
    (Functor.KInjectiveModel.extensionDesc_fac R _ _)).mp hNative

/-- Only the unique inverse of the specified model extension map is used. -/
def directImageRestrictNativeModelIso :
    Functor.KInjectiveModel.derived R ≅ Adjunction.Derived.KInjective.right R := by
  letI := directImageRestrictNativeModelHom_isIso R
  exact asIso (directImageRestrictNativeModelHom R)

variable (U : B ⥤ C) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]

def directImageRestrictCochainPostcomposeIso :
    (R.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙
        U.mapDerivedCategory ≅
      (R ⋙ U).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (R.mapHomologicalComplex (ComplexShape.up ℤ))
      U.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (Iso.refl (R ⋙ U)) (ComplexShape.up ℤ))
      DerivedCategory.Q

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem directImageRestrictPostcomposeIso_unit :
    Functor.whiskerRight (Functor.KInjectiveModel.unit R) U.mapDerivedCategory ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft DerivedCategory.Q
          (Functor.KInjectiveModel.postcomposeIso R U).hom =
      (directImageRestrictCochainPostcomposeIso R U).hom ≫
        Functor.KInjectiveModel.unit (R ⋙ U) := by
  ext K
  have h := (directImageRestrictCochainPostcomposeIso R U).hom.naturality
    ((CochainComplex.KInjectiveResolution.Construction.augmentation A).app K)
  simpa [Functor.KInjectiveModel.postcomposeIso,
    Functor.KInjectiveModel.postcomposeOnCochains,
    Functor.KInjectiveModel.postcomposeOnInput, Functor.KInjectiveModel.unit,
    directImageRestrictCochainPostcomposeIso, Localization.liftNatIso,
    Localization.liftNatTrans_app, Localization.Lifting.iso,
    Functor.comp_obj, Functor.comp_map, Functor.KInjectiveModel.ordinaryCochain,
    Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
    ← CategoryTheory.Functor.map_comp] using
    congrArg (fun a ↦ a ≫ (Functor.KInjectiveModel.fac (R ⋙ U)).inv.app K) h

def directImageRestrictModelIso :
    Adjunction.Derived.KInjective.right R ⋙ U.mapDerivedCategory ≅
      Functor.KInjectiveModel.derived (R ⋙ U) :=
  Functor.isoWhiskerRight (directImageRestrictNativeModelIso R).symm U.mapDerivedCategory ≪≫
    Functor.KInjectiveModel.postcomposeIso R U

set_option backward.isDefEq.respectTransparency false in
private theorem directImageRestrictModelIso_unit :
    Functor.whiskerRight (Adjunction.Derived.KInjective.rightUnit R) U.mapDerivedCategory ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft DerivedCategory.Q (directImageRestrictModelIso R U).hom =
      (directImageRestrictCochainPostcomposeIso R U).hom ≫
        Functor.KInjectiveModel.unit (R ⋙ U) := by
  ext K
  let e := directImageRestrictNativeModelIso R
  let V := U.mapDerivedCategory
  have h := NatTrans.congr_app (Functor.KInjectiveModel.extensionDesc_fac R
    (Adjunction.Derived.KInjective.right R) (Adjunction.Derived.KInjective.rightUnit R)) K
  change (Functor.KInjectiveModel.unit R).app K ≫ e.hom.app (DerivedCategory.Q.obj K) =
    (Adjunction.Derived.KInjective.rightUnit R).app K at h
  have hi : (Adjunction.Derived.KInjective.rightUnit R).app K ≫
      e.inv.app (DerivedCategory.Q.obj K) = (Functor.KInjectiveModel.unit R).app K := by
    rw [← h]
    simp only [Category.assoc, Iso.hom_inv_id_app]
    exact Category.comp_id _
  change (V.map ((Adjunction.Derived.KInjective.rightUnit R).app K) ≫ 𝟙 _ ≫
      (V.map (e.inv.app (DerivedCategory.Q.obj K)) ≫
        (Functor.KInjectiveModel.postcomposeIso R U).hom.app (DerivedCategory.Q.obj K))) = _
  rw [Category.id_comp, ← V.map_comp_assoc, hi]
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.whiskerLeft_app, Category.id_comp] using
    NatTrans.congr_app (directImageRestrictPostcomposeIso_unit R U) K

/-- Extend the actual cochain comparison on the specified K-injective model. -/
def directImageRestrictExplicitComparison
    (T : DerivedCategory A ⥤ DerivedCategory C)
    (β : (R.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙
      U.mapDerivedCategory ⟶ DerivedCategory.Q ⋙ T) :
    Adjunction.Derived.KInjective.right R ⋙ U.mapDerivedCategory ⟶ T :=
  (directImageRestrictModelIso R U).hom ≫
    Functor.KInjectiveModel.extensionDesc (R ⋙ U) T
      ((directImageRestrictCochainPostcomposeIso R U).inv ≫ β)

private theorem directImageRestrictExplicitComparison_fac
    (T : DerivedCategory A ⥤ DerivedCategory C)
    (β : (R.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙
      U.mapDerivedCategory ⟶ DerivedCategory.Q ⋙ T) :
    Functor.whiskerRight (Adjunction.Derived.KInjective.rightUnit R) U.mapDerivedCategory ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft DerivedCategory.Q (directImageRestrictExplicitComparison R U T β) = β := by
  dsimp only [directImageRestrictExplicitComparison]
  calc
    _ = (Functor.whiskerRight (Adjunction.Derived.KInjective.rightUnit R) U.mapDerivedCategory ≫
          (Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft DerivedCategory.Q (directImageRestrictModelIso R U).hom) ≫
        Functor.whiskerLeft DerivedCategory.Q
          (Functor.KInjectiveModel.extensionDesc (R ⋙ U) T
            ((directImageRestrictCochainPostcomposeIso R U).inv ≫ β)) := by
      simp only [Functor.whiskerLeft_comp, Category.assoc]
    _ = ((directImageRestrictCochainPostcomposeIso R U).hom ≫
        Functor.KInjectiveModel.unit (R ⋙ U)) ≫
        Functor.whiskerLeft DerivedCategory.Q
          (Functor.KInjectiveModel.extensionDesc (R ⋙ U) T
            ((directImageRestrictCochainPostcomposeIso R U).inv ≫ β)) := by
      rw [directImageRestrictModelIso_unit]
    _ = β := by
      rw [Category.assoc]
      erw [Functor.KInjectiveModel.extensionDesc_fac]
      exact Iso.hom_inv_id_assoc _ _

end ExplicitComparison

set_option backward.isDefEq.respectTransparency false in
/-- The K-injective/right-derived property of the explicit source unit. -/
theorem directImageRestrictSourceUnit_isRightDerived (f : Y ⟶ X)
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1})]
    [(sheafPushforwardAbelian f).Additive]
    [∀ P : (Over Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (Over.map f).op.HasPointwiseRightKanExtension P] :
    (bigDirectImage f ⋙ relocalization (𝟙 X)).IsRightDerivedFunctor
      (directImageRestrictSourceUnit f)
      (HomologicalComplex.quasiIso
        (Sheaf (overEtaleTopology Y) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ)) := by
  let R := (Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
    (overEtaleTopology Y) (overEtaleTopology X)
  let U := inverseImage (𝟙 X)
  refine ⟨(Functor.isLeftKanExtension_iff_of_iso₂
    (directImageRestrictSourceUnit f) (Functor.KInjectiveModel.unit (R ⋙ U))
    (directImageRestrictCochainPostcomposeIso R U) (directImageRestrictModelIso R U) ?_).mpr ?_⟩
  · change (Functor.whiskerRight (Adjunction.Derived.KInjective.rightUnit R)
        U.mapDerivedCategory ≫ (Functor.associator _ _ _).hom) ≫
        Functor.whiskerLeft DerivedCategory.Q (directImageRestrictModelIso R U).hom =
      (directImageRestrictCochainPostcomposeIso R U).hom ≫ Functor.KInjectiveModel.unit (R ⋙ U)
    simpa only [Category.assoc] using directImageRestrictModelIso_unit R U
  · exact Functor.IsRightDerivedFunctor.isLeftKanExtension
      (Functor.KInjectiveModel.derived (R ⋙ U)) (Functor.KInjectiveModel.unit (R ⋙ U))
      (HomologicalComplex.quasiIso
        (Sheaf (overEtaleTopology Y) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))

/-- The public comparison map obtained by the K-injective/right-derived extension of 0DG9. -/
def directImageRestrictComparison (f : Y ⟶ X)
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1})]
    [(sheafPushforwardAbelian f).Additive]
    [∀ P : (Over Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (Over.map f).op.HasPointwiseRightKanExtension P] :
    bigDirectImage f ⋙ relocalization (𝟙 X) ⟶ relocalization (𝟙 Y) ⋙ directImage f := by
  exact directImageRestrictExplicitComparison
    ((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
      (overEtaleTopology Y) (overEtaleTopology X))
    (inverseImage (𝟙 X)) (relocalization (𝟙 Y) ⋙ directImage f)
    (directImageRestrictComparisonCochain f)

set_option backward.isDefEq.respectTransparency false in
/-- The derived comparison has the advertised right-derived-unit specification. -/
theorem directImageRestrictComparison_spec (f : Y ⟶ X)
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1})]
    [(sheafPushforwardAbelian f).Additive]
    [∀ P : (Over Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (Over.map f).op.HasPointwiseRightKanExtension P] :
    ∀ K : CochainComplex (Sheaf (overEtaleTopology Y) AddCommGrpCat.{u + 1}) ℤ,
      (relocalization (𝟙 X)).map
          ((Adjunction.Derived.KInjective.rightUnit
            ((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
              (overEtaleTopology Y) (overEtaleTopology X))).app K) ≫
        (directImageRestrictComparison f).app (DerivedCategory.Q.obj K) =
      directImageRestrictComparisonCochainApp f K := by
  intro K
  let R := (Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
    (overEtaleTopology Y) (overEtaleTopology X)
  let U := inverseImage (𝟙 X)
  let T := relocalization (𝟙 Y) ⋙ directImage f
  let β := directImageRestrictComparisonCochain f
  have h := NatTrans.congr_app (directImageRestrictExplicitComparison_fac R U T β) K
  change U.mapDerivedCategory.map ((Adjunction.Derived.KInjective.rightUnit R).app K) ≫
      (directImageRestrictExplicitComparison R U T β).app (DerivedCategory.Q.obj K) = β.app K
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.whiskerLeft_app, Category.id_comp] using h

set_option backward.isDefEq.respectTransparency false in
/-- The right-derived unit determines the comparison, independently of its construction. -/
theorem directImageRestrictComparison_ext (f : Y ⟶ X)
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1})]
    [(sheafPushforwardAbelian f).Additive]
    [∀ P : (Over Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (Over.map f).op.HasPointwiseRightKanExtension P]
    (τ τ' : bigDirectImage f ⋙ relocalization (𝟙 X) ⟶
      relocalization (𝟙 Y) ⋙ directImage f)
    (h : ∀ K : CochainComplex (Sheaf (overEtaleTopology Y) AddCommGrpCat.{u + 1}) ℤ,
      (relocalization (𝟙 X)).map
          ((Adjunction.Derived.KInjective.rightUnit
            ((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
              (overEtaleTopology Y) (overEtaleTopology X))).app K) ≫
        τ.app (DerivedCategory.Q.obj K) =
      (relocalization (𝟙 X)).map
          ((Adjunction.Derived.KInjective.rightUnit
            ((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
              (overEtaleTopology Y) (overEtaleTopology X))).app K) ≫
        τ'.app (DerivedCategory.Q.obj K)) : τ = τ' := by
  letI := directImageRestrictSourceUnit_isRightDerived f
  apply (bigDirectImage f ⋙ relocalization (𝟙 X)).rightDerived_ext
    (directImageRestrictSourceUnit f)
    (HomologicalComplex.quasiIso
      (Sheaf (overEtaleTopology Y) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))
  ext K
  simpa only [directImageRestrictSourceUnit, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Category.comp_id] using h K

/-- The explicit comparison is invertible by its unit characterization and the existing comparison theorem. -/
theorem directImageRestrictComparison_isIso (f : Y ⟶ X)
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1})]
    [(sheafPushforwardAbelian f).Additive]
    [∀ P : (Over Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (Over.map f).op.HasPointwiseRightKanExtension P] :
    IsIso (directImageRestrictComparison f) := by
  obtain ⟨τ, hτ, _⟩ := directImageRestrict_comparison f
  have h : τ = directImageRestrictComparison f :=
    directImageRestrictComparison_ext f τ (directImageRestrictComparison f)
      (fun K ↦ (hτ.2 K).trans (directImageRestrictComparison_spec f K).symm)
  exact h ▸ hτ.1

/-- Restriction of a big étale derived direct image agrees with small-site direct image. -/
theorem directImageRestrict (f : Y ⟶ X)
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1})]
    [(sheafPushforwardAbelian f).Additive]
    [∀ P : (Over Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (Over.map f).op.HasPointwiseRightKanExtension P]
    (K : DerivedCategory (Sheaf (overEtaleTopology Y) AddCommGrpCat.{u + 1})) :
    IsIsomorphic ((relocalization (𝟙 X)).obj ((bigDirectImage f).obj K))
      ((directImage f).obj ((relocalization (𝟙 Y)).obj K)) := by
  letI : IsIso (directImageRestrictComparison f) :=
      directImageRestrictComparison_isIso f
  exact ⟨@asIso _ _ _ _ ((directImageRestrictComparison f).app K)
    (NatIso.isIso_app_of_isIso (directImageRestrictComparison f) K)⟩

/-- Derived restriction commutes with direct image across an arbitrary cartesian square. -/
theorem directImageRelocalization
    {X' Y' : AlgebraicSpace S} (f : Y ⟶ X) (g : X' ⟶ X)
    (g' : Y' ⟶ Y) (f' : Y' ⟶ X') (hcart : IsPullback g' f' f g)
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology Y') AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X') AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y') AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X') AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1})]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u + 1})]
    [(sheafPushforwardAbelian f').Additive]
    [∀ P : (Over Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (Over.map f).op.HasPointwiseRightKanExtension P]
    [∀ P : (Over Y')ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (Over.map f').op.HasPointwiseRightKanExtension P]
    (K : DerivedCategory (Sheaf (overEtaleTopology Y) AddCommGrpCat.{u + 1})) :
    IsIsomorphic ((relocalization g).obj ((bigDirectImage f).obj K))
      ((directImage f').obj ((relocalization g').obj K)) :=
  sorry

end AlgebraicGeometry.AlgebraicSpace.Etale.Derived

namespace AlgebraicGeometry.AlgebraicSpace.Etale.Module.Derived

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- Restriction of a big étale module direct image agrees with small-site direct image. -/
theorem directImageRestrict (f : Y ⟶ X)
    [UnivLE.{u + 1, u + 1}]
    [(SheafOfModules.pushforward.{u + 1} (smallChartStructureMap Y)).IsRightAdjoint]
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (SheafOfModules.{u + 1} (structureSheaf Y))] [IsGrothendieckAbelian (SheafOfModules.{u + 1} (structureSheaf X))]
    [IsGrothendieckAbelian (SheafOfModules.{u + 1} (Big.structureSheaf Y))]
    [IsGrothendieckAbelian (SheafOfModules.{u + 1} (Big.structureSheaf X))]
    (K : ModuleDerived.{u + 1} (Big.ringedSite Y)) :
    IsIsomorphic ((relocalizationModuleDerived (𝟙 X)).obj ((bigDirectImage f).obj K))
      ((smallDirectImage f).obj ((relocalizationModuleDerived (𝟙 Y)).obj K)) :=
  by
    letI : IsIso (directImageRestrictComparison f) :=
    directImageRestrictComparison_isIso f
    exact ⟨@asIso _ _ _ _ ((directImageRestrictComparison f).app K)
      (NatIso.isIso_app_of_isIso (directImageRestrictComparison f) K)⟩

/-- Restriction commutes with module direct image across an arbitrary cartesian square. -/
theorem directImageRelocalization
    {X' Y' : AlgebraicSpace S} (f : Y ⟶ X) (g : X' ⟶ X)
    (g' : Y' ⟶ Y) (f' : Y' ⟶ X') (hcart : IsPullback g' f' f g)
    [UnivLE.{u + 1, u + 1}]
    [(SheafOfModules.pushforward.{u + 1} (smallChartStructureMap Y')).IsRightAdjoint]
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology Y') AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology X') AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y') AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X') AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (SheafOfModules.{u + 1} (structureSheaf Y'))] [IsGrothendieckAbelian (SheafOfModules.{u + 1} (structureSheaf X'))]
    [IsGrothendieckAbelian (SheafOfModules.{u + 1} (Big.structureSheaf Y))]
    [IsGrothendieckAbelian (SheafOfModules.{u + 1} (Big.structureSheaf X))]
    (K : ModuleDerived.{u + 1} (Big.ringedSite Y)) :
    IsIsomorphic ((relocalizationModuleDerived g).obj ((bigDirectImage f).obj K))
      ((smallDirectImage f').obj ((relocalizationModuleDerived g').obj K)) :=
  sorry

/-- Big étale module inverse image commutes with derived direct image on a cartesian square.
The target is the derived category of modules on the big ringed site `(Spaces/X')_étale`. -/
theorem bigBaseChange
    {X' Y' : AlgebraicSpace S} (f : Y ⟶ X) (g : X' ⟶ X)
    (g' : Y' ⟶ Y) (f' : Y' ⟶ X') (hcart : IsPullback g' f' f g)
    [UnivLE.{u + 1, u + 1}]
    [HasSheafify (overEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology Y') AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X') AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (SheafOfModules.{u + 1} (Big.structureSheaf Y))]
    [IsGrothendieckAbelian (SheafOfModules.{u + 1} (Big.structureSheaf X))]
    [IsGrothendieckAbelian (SheafOfModules.{u + 1} (Big.structureSheaf Y'))]
    [IsGrothendieckAbelian (SheafOfModules.{u + 1} (Big.structureSheaf X'))]
    (K : ModuleDerived.{u + 1} (Big.ringedSite Y)) :
    IsIsomorphic ((bigInverseImage g).obj ((bigDirectImage f).obj K))
      ((bigDirectImage f').obj ((bigInverseImage g').obj K)) :=
  sorry

end AlgebraicGeometry.AlgebraicSpace.Etale.Module.Derived

end
