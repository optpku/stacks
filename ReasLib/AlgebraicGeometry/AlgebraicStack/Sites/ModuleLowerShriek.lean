module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Ringed

/-!
# Module lower shriek along lisse-étale and flat-fppf inclusions

Restriction of modules along the lisse-étale and flat-fppf inclusions of an
algebraic stack admits a left adjoint, the specialization of the continuous and
cocontinuous module lower shriek. The forgetful mate compares this adjoint with
abelian lower shriek, and the unit encodes `g^* g_! = id`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open RingedSite.Cocontinuous

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

/-- Restriction of étale modules to the lisse-étale site, i.e. module inverse
image along the lisse-étale inclusion. -/
abbrev lisseEtaleModuleInverseImage (X : GroupoidsOver S) [AlgebraicStack X] :
    SheafOfModules.{u} (etaleStructureSheaf X) ⥤
      SheafOfModules.{u} (lisseEtaleStructureSheaf X) :=
  moduleInverseImage (lisseEtaleInclusion X) (etaleStructureSheaf X)

/-- Module lower shriek from the lisse-étale site to the associated étale site. -/
abbrev lisseEtaleModuleLowerShriek (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint] :
    SheafOfModules.{u} (lisseEtaleStructureSheaf X) ⥤
      SheafOfModules.{u} (etaleStructureSheaf X) :=
  letI := h
  (lisseEtaleModuleInverseImage X).leftAdjoint

namespace lisseEtaleModuleLowerShriek

/-- Module lower shriek is left adjoint to lisse-étale module inverse image. -/
def adjunction (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint] :
    lisseEtaleModuleLowerShriek X ⊣ lisseEtaleModuleInverseImage X :=
  letI := h
  Adjunction.ofIsRightAdjoint (lisseEtaleModuleInverseImage X)

/-- Hom-sets out of lisse-étale module lower shriek are morphisms into restriction. -/
def homEquiv (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    (F : SheafOfModules.{u} (lisseEtaleStructureSheaf X))
    (G : SheafOfModules.{u} (etaleStructureSheaf X)) :
    ((lisseEtaleModuleLowerShriek X).obj F ⟶ G) ≃
      (F ⟶ (lisseEtaleModuleInverseImage X).obj G) :=
  letI := h
  (adjunction X).homEquiv F G

/-- Canonical mate from abelian lower shriek after forgetting module structure to
forgetting after module lower shriek, along the lisse-étale inclusion.
The abelian sheafification and Kan-extension hypotheses express a bounded-site
size convention. -/
def underlyingComparison (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify X.etaleTopology AddCommGrpCat.{u}]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u},
      (lisseEtaleInclusion X).op.HasLeftKanExtension P] :
    SheafOfModules.toSheaf.{u} (lisseEtaleStructureSheaf X) ⋙
        lisseEtaleAbelianLowerShriek X ⟶
      lisseEtaleModuleLowerShriek X ⋙
        SheafOfModules.toSheaf.{u} (etaleStructureSheaf X) :=
  letI := h
  ((mateEquiv
      (adjunction X)
      ((lisseEtaleInclusion X).sheafAdjunctionContinuous AddCommGrpCat.{u}
        (lisseEtaleTopology X) X.etaleTopology)).symm
    (moduleInverseImage.underlyingIso (J := lisseEtaleTopology X)
      (K := X.etaleTopology) (lisseEtaleInclusion X) (etaleStructureSheaf X)).hom).natTrans

/-- Lisse-étale module lower shriek agrees with abelian lower shriek under the
bounded-site sheafification and Kan-extension hypotheses. -/
instance underlyingComparison_isIso (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify X.etaleTopology AddCommGrpCat.{u}]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u},
      (lisseEtaleInclusion X).op.HasLeftKanExtension P] :
    IsIso (underlyingComparison X) :=
  sorry

/-- The canonical comparison from module lower shriek of the lisse-étale
structure sheaf to the étale structure sheaf is an isomorphism. -/
instance structureSheafComparison_isIso (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [hs : HasSheafify X.etaleTopology AddCommGrpCat.{u}]
    [hKan : ∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u},
      (lisseEtaleInclusion X).op.HasLeftKanExtension P] :
    IsIso (SheafOfModules.pullbackObjUnitToUnit (F := lisseEtaleInclusion X)
      (𝟙 (lisseEtaleStructureSheaf X) :
        lisseEtaleStructureSheaf X ⟶
          ((lisseEtaleInclusion X).sheafPushforwardContinuous RingCat.{u}
            (lisseEtaleTopology X) X.etaleTopology).obj (etaleStructureSheaf X))) :=
  by
    let _ := hs
    let _ := hKan
    exact sorry

end lisseEtaleModuleLowerShriek

/-- The unit `id ⟶ g^* g_!` is an isomorphism on lisse-étale modules. -/
theorem lisseEtaleModuleLowerShriek_unit_app_isIso (X : GroupoidsOver S)
    [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [hs : HasSheafify X.etaleTopology AddCommGrpCat.{u}]
    [hKan : ∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u},
      (lisseEtaleInclusion X).op.HasLeftKanExtension P]
    (F : SheafOfModules.{u} (lisseEtaleStructureSheaf X)) :
    IsIso ((lisseEtaleModuleLowerShriek.adjunction X).unit.app F) :=
  by
    letI := h
    let _ := hs
    let _ := hKan
    exact sorry

/-- Restriction of fppf modules to the flat-fppf site, i.e. module inverse image
along the flat-fppf inclusion. -/
abbrev flatFppfModuleInverseImage (X : GroupoidsOver S) [AlgebraicStack X] :
    SheafOfModules.{u} (structureSheaf X) ⥤
      SheafOfModules.{u} (flatFppfStructureSheaf X) :=
  moduleInverseImage (flatFppfInclusion X) (structureSheaf X)

/-- Module lower shriek from the flat-fppf site to the inherited fppf site. -/
abbrev flatFppfModuleLowerShriek (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint] :
    SheafOfModules.{u} (flatFppfStructureSheaf X) ⥤
      SheafOfModules.{u} (structureSheaf X) :=
  letI := h
  (flatFppfModuleInverseImage X).leftAdjoint

namespace flatFppfModuleLowerShriek

/-- Module lower shriek is left adjoint to flat-fppf module inverse image. -/
def adjunction (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint] :
    flatFppfModuleLowerShriek X ⊣ flatFppfModuleInverseImage X :=
  letI := h
  Adjunction.ofIsRightAdjoint (flatFppfModuleInverseImage X)

/-- Hom-sets out of flat-fppf module lower shriek are morphisms into restriction. -/
def homEquiv (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    (F : SheafOfModules.{u} (flatFppfStructureSheaf X))
    (G : SheafOfModules.{u} (structureSheaf X)) :
    ((flatFppfModuleLowerShriek X).obj F ⟶ G) ≃
      (F ⟶ (flatFppfModuleInverseImage X).obj G) :=
  letI := h
  (adjunction X).homEquiv F G

/-- Canonical mate from abelian lower shriek after forgetting module structure to
forgetting after module lower shriek, along the flat-fppf inclusion.
The abelian sheafification and Kan-extension hypotheses express a bounded-site
size convention. -/
def underlyingComparison (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (inheritedFppfTopology X) AddCommGrpCat.{u}]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ AddCommGrpCat.{u},
      (flatFppfInclusion X).op.HasLeftKanExtension P] :
    SheafOfModules.toSheaf.{u} (flatFppfStructureSheaf X) ⋙
        flatFppfAbelianLowerShriek X ⟶
      flatFppfModuleLowerShriek X ⋙
        SheafOfModules.toSheaf.{u} (structureSheaf X) :=
  letI := h
  ((mateEquiv
      (adjunction X)
      ((flatFppfInclusion X).sheafAdjunctionContinuous AddCommGrpCat.{u}
        (flatFppfTopology X) (inheritedFppfTopology X))).symm
    (moduleInverseImage.underlyingIso (J := flatFppfTopology X)
      (K := inheritedFppfTopology X) (flatFppfInclusion X) (structureSheaf X)).hom).natTrans

/-- Flat-fppf module lower shriek agrees with abelian lower shriek under the
bounded-site sheafification and Kan-extension hypotheses. -/
instance underlyingComparison_isIso (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (inheritedFppfTopology X) AddCommGrpCat.{u}]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ AddCommGrpCat.{u},
      (flatFppfInclusion X).op.HasLeftKanExtension P] :
    IsIso (underlyingComparison X) :=
  sorry

/-- The canonical comparison from module lower shriek of the flat-fppf
structure sheaf to the fppf structure sheaf is an isomorphism. -/
instance structureSheafComparison_isIso (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [hs : HasSheafify (inheritedFppfTopology X) AddCommGrpCat.{u}]
    [hKan : ∀ P : (flatFppfSite X)ᵒᵖ ⥤ AddCommGrpCat.{u},
      (flatFppfInclusion X).op.HasLeftKanExtension P] :
    IsIso (SheafOfModules.pullbackObjUnitToUnit (F := flatFppfInclusion X)
      (𝟙 (flatFppfStructureSheaf X) :
        flatFppfStructureSheaf X ⟶
          ((flatFppfInclusion X).sheafPushforwardContinuous RingCat.{u}
            (flatFppfTopology X) (inheritedFppfTopology X)).obj (structureSheaf X))) :=
  by
    let _ := hs
    let _ := hKan
    exact sorry

end flatFppfModuleLowerShriek

/-- The unit `id ⟶ g^* g_!` is an isomorphism on flat-fppf modules. -/
theorem flatFppfModuleLowerShriek_unit_app_isIso (X : GroupoidsOver S)
    [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [hs : HasSheafify (inheritedFppfTopology X) AddCommGrpCat.{u}]
    [hKan : ∀ P : (flatFppfSite X)ᵒᵖ ⥤ AddCommGrpCat.{u},
      (flatFppfInclusion X).op.HasLeftKanExtension P]
    (F : SheafOfModules.{u} (flatFppfStructureSheaf X)) :
    IsIso ((flatFppfModuleLowerShriek.adjunction X).unit.app F) :=
  by
    letI := h
    let _ := hs
    let _ := hKan
    exact sorry

end AlgebraicGeometry.AlgebraicStack
