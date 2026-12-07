module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Module
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Homotopy

/-! # Unbounded derived module functors on étale sites of algebraic spaces -/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale.Module.Derived

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- The unbounded derived small étale module direct image in coefficient universe `u + 1`. -/
noncomputable def smallDirectImage (f : Y ⟶ X)
    [UnivLE.{u + 1, u + 1}]
    [(SheafOfModules.pushforward.{u + 1} (smallChartStructureMap Y)).IsRightAdjoint]
    [IsGrothendieckAbelian (RingedSite.ModuleCat.{u + 1} (ringedSite Y))] :
    ModuleDerived.{u + 1} (ringedSite Y) ⥤ ModuleDerived.{u + 1} (ringedSite X) :=
  @Adjunction.Derived.KInjective.right
    (RingedSite.ModuleCat.{u + 1} (ringedSite X))
    (RingedSite.ModuleCat.{u + 1} (ringedSite Y)) _ _ _ _
    (moduleCat_hasDerivedCategory (ringedSite X))
    (moduleCat_hasDerivedCategory (ringedSite Y))
    (etaleSmallModulePushforward f) inferInstance inferInstance

/-- Derived small étale module direct image is the K-injective right-derived geometric pushforward. -/
theorem smallDirectImage_eq (f : Y ⟶ X)
    [UnivLE.{u + 1, u + 1}]
    [(SheafOfModules.pushforward.{u + 1} (smallChartStructureMap Y)).IsRightAdjoint]
    [IsGrothendieckAbelian (RingedSite.ModuleCat.{u + 1} (ringedSite Y))] :
    smallDirectImage f =
      @Adjunction.Derived.KInjective.right
        (RingedSite.ModuleCat.{u + 1} (ringedSite X))
        (RingedSite.ModuleCat.{u + 1} (ringedSite Y)) _ _ _ _
        (moduleCat_hasDerivedCategory (ringedSite X))
        (moduleCat_hasDerivedCategory (ringedSite Y))
        (etaleSmallModulePushforward f) inferInstance inferInstance := rfl

/-- The unbounded derived direct image of modules on big étale slice sites. -/
noncomputable def bigDirectImage (f : Y ⟶ X)
    [UnivLE.{u + 1, u + 1}]
    [IsGrothendieckAbelian (RingedSite.ModuleCat.{u + 1} (Big.ringedSite Y))] :
    ModuleDerived.{u + 1} (Big.ringedSite Y) ⥤
      ModuleDerived.{u + 1} (Big.ringedSite X) :=
  @Adjunction.Derived.KInjective.right
    (RingedSite.ModuleCat.{u + 1} (Big.ringedSite X))
    (RingedSite.ModuleCat.{u + 1} (Big.ringedSite Y)) _ _ _ _
    (moduleCat_hasDerivedCategory (Big.ringedSite X))
    (moduleCat_hasDerivedCategory (Big.ringedSite Y))
    (Module.bigDirectImage f) inferInstance inferInstance

/-- Derived big étale module direct image is K-injective right-derived pushforward. -/
theorem bigDirectImage_eq (f : Y ⟶ X)
    [UnivLE.{u + 1, u + 1}]
    [IsGrothendieckAbelian (RingedSite.ModuleCat.{u + 1} (Big.ringedSite Y))] :
    bigDirectImage f =
      @Adjunction.Derived.KInjective.right
        (RingedSite.ModuleCat.{u + 1} (Big.ringedSite X))
        (RingedSite.ModuleCat.{u + 1} (Big.ringedSite Y)) _ _ _ _
        (moduleCat_hasDerivedCategory (Big.ringedSite X))
        (moduleCat_hasDerivedCategory (Big.ringedSite Y))
        (Module.bigDirectImage f) inferInstance inferInstance := rfl

section RestrictionComparison

variable (f : Y ⟶ X)
variable [UnivLE.{u + 1, u + 1}]
variable [(SheafOfModules.pushforward.{u + 1} (smallChartStructureMap Y)).IsRightAdjoint]
variable [IsGrothendieckAbelian (RingedSite.ModuleCat.{u + 1} (Big.ringedSite Y))]
variable [IsGrothendieckAbelian (RingedSite.ModuleCat.{u + 1} (ringedSite Y))]
variable [IsGrothendieckAbelian (RingedSite.ModuleCat.{u + 1} (Big.ringedSite X))]
variable [IsGrothendieckAbelian (RingedSite.ModuleCat.{u + 1} (ringedSite X))]

set_option backward.isDefEq.respectTransparency false in
/-- The cochain unit of the big direct image followed by exact restriction.
The K-injective universal property remains universal after this postcomposition. -/
def directImageRestrictSourceUnit :
    ((Module.bigDirectImage f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) ⋙ relocalizationModuleDerived (𝟙 X) ⟶
    DerivedCategory.Q ⋙ (bigDirectImage f ⋙ relocalizationModuleDerived (𝟙 X)) :=
  Functor.whiskerRight (Adjunction.Derived.KInjective.rightUnit (Module.bigDirectImage f))
    (relocalizationModuleDerived (𝟙 X)) ≫ (Functor.associator _ _ _).hom

set_option backward.isDefEq.respectTransparency false in
/-- Apply the coefficient-compatible 0DG9 map on complexes, then the small direct-image unit.
All factors are specified natural transformations, including both exact restriction factors. -/
def directImageRestrictTargetUnit :
    ((Module.bigDirectImage f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) ⋙ relocalizationModuleDerived (𝟙 X) ⟶
    DerivedCategory.Q ⋙ (relocalizationModuleDerived (𝟙 Y) ⋙ smallDirectImage f) :=
  (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft ((Module.bigDirectImage f).mapHomologicalComplex (ComplexShape.up ℤ))
      (relocalizationModuleFunctor (𝟙 X)).mapDerivedCategoryFactors.hom ≫
    (Functor.associator _ _ _).inv ≫
    (Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl (Module.bigDirectImage f ⋙ relocalizationModuleFunctor (𝟙 X)))
        (ComplexShape.up ℤ)) DerivedCategory.Q).hom ≫
    Functor.whiskerRight
      (NatTrans.mapHomologicalComplex
        (AlgebraicGeometry.AlgebraicSpace.Etale.Module.directImageRestrictUnderivedIso f).hom
        (ComplexShape.up ℤ)) DerivedCategory.Q ≫
    (Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl (relocalizationModuleFunctor (𝟙 Y) ⋙ etaleSmallModulePushforward f))
        (ComplexShape.up ℤ)).symm DerivedCategory.Q).hom ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft
      ((relocalizationModuleFunctor (𝟙 Y)).mapHomologicalComplex (ComplexShape.up ℤ))
      (Adjunction.Derived.KInjective.rightUnit (etaleSmallModulePushforward f)) ≫
    (Functor.associator _ _ _).inv ≫
    (Functor.isoWhiskerRight (relocalizationModuleFunctor (𝟙 Y)).mapDerivedCategoryFactors.symm
      (smallDirectImage f)).hom ≫
    (Functor.associator _ _ _).hom

set_option backward.isDefEq.respectTransparency false in
/-- The canonical module derived comparison of 0DGA(2). The same actual K-injective
resolution computes the big direct image and its exact restriction. The final map
is the K-injective model's explicit extension map for the coefficient-compatible
0DG9 transformation. No map is chosen from a deferred comparison theorem. -/
def directImageRestrictComparison :
    bigDirectImage f ⋙ relocalizationModuleDerived (𝟙 X) ⟶
      relocalizationModuleDerived (𝟙 Y) ⋙ smallDirectImage f := by
  let P := Module.bigDirectImage f
  let G := relocalizationModuleFunctor (𝟙 X)
  let H := relocalizationModuleDerived (𝟙 Y) ⋙ smallDirectImage f
  letI : (bigDirectImage f).IsRightDerivedFunctor
      (Functor.RightDerived.Homotopy.unit P)
      (HomotopyCategory.quasiIso
        (RingedSite.ModuleCat.{u + 1} (Big.ringedSite Y)) (ComplexShape.up ℤ)) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit _ _ _
  letI := Functor.KInjectiveModel.Homotopy.isRightDerived P
  let e : Functor.KInjectiveModel.derived P ≅ bigDirectImage f :=
    Functor.rightDerivedUnique
      (RF := Functor.KInjectiveModel.derived P) (RF' := bigDirectImage f)
      (α := Functor.KInjectiveModel.Homotopy.unit P)
      (α'₂ := Functor.RightDerived.Homotopy.unit P)
      (W := HomotopyCategory.quasiIso
        (RingedSite.ModuleCat.{u + 1} (Big.ringedSite Y)) (ComplexShape.up ℤ))
  let β : (P ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ H :=
    (Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (Iso.refl (P ⋙ G))
        (ComplexShape.up ℤ)).symm DerivedCategory.Q).hom ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (P.mapHomologicalComplex (ComplexShape.up ℤ))
      G.mapDerivedCategoryFactors.inv ≫
    (Functor.associator _ _ _).inv ≫ directImageRestrictTargetUnit f
  exact (Functor.isoWhiskerRight e.symm (relocalizationModuleDerived (𝟙 X))).hom ≫
    (Functor.KInjectiveModel.postcomposeIso P G).hom ≫
    Functor.KInjectiveModel.extensionDesc (P ⋙ G) H β

/-- The module comparison is normalized by the actual K-injective units and the
coefficient-compatible underived 0DG9 map.  This equation is the public
specification of the comparison used by all module facades. -/
theorem directImageRestrictComparison_spec :
    directImageRestrictSourceUnit f ≫
        Functor.whiskerLeft DerivedCategory.Q (directImageRestrictComparison f) =
      directImageRestrictTargetUnit f := by
  sorry

/-- The coefficient-compatible derived 0DG9 comparison is invertible. -/
theorem directImageRestrictComparison_isIso :
    IsIso (directImageRestrictComparison f) := by
  sorry

end RestrictionComparison

/-- Postcomposition inverse image on big étale module sheaves is an exact functor. -/
noncomputable def bigInverseImageExact (g : Y ⟶ X) :
    SheafOfModules.{u + 1} (Big.structureSheaf X) ⥤ₑ
      SheafOfModules.{u + 1} (Big.structureSheaf Y) :=
  ⟨Module.bigInverseImage g, sorry⟩

/-- Derived inverse image on big étale module sheaves along postcomposition. -/
noncomputable def bigInverseImage (g : Y ⟶ X)
    [UnivLE.{u + 1, u + 1}] :
    ModuleDerived.{u + 1} (Big.ringedSite X) ⥤
      ModuleDerived.{u + 1} (Big.ringedSite Y) :=
  @ExactFunctor.mapDerivedCategory
    (RingedSite.ModuleCat.{u + 1} (Big.ringedSite X)) _ _
    (moduleCat_hasDerivedCategory (Big.ringedSite X))
    (RingedSite.ModuleCat.{u + 1} (Big.ringedSite Y)) _ _
    (moduleCat_hasDerivedCategory (Big.ringedSite Y))
    (bigInverseImageExact g)

/-- Derived big étale module inverse image is induced by the exact postcomposition functor. -/
theorem bigInverseImage_eq (g : Y ⟶ X)
    [UnivLE.{u + 1, u + 1}] :
    bigInverseImage g =
      @ExactFunctor.mapDerivedCategory
        (RingedSite.ModuleCat.{u + 1} (Big.ringedSite X)) _ _
        (moduleCat_hasDerivedCategory (Big.ringedSite X))
        (RingedSite.ModuleCat.{u + 1} (Big.ringedSite Y)) _ _
        (moduleCat_hasDerivedCategory (Big.ringedSite Y))
        (bigInverseImageExact g) := rfl

end AlgebraicGeometry.AlgebraicSpace.Etale.Module.Derived

end
