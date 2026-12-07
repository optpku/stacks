module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology and derived direct image on ringed sites

This file records the presheaf-level Leray comparison for a morphism of ringed sites and its
sheafified consequence.  The cohomology presheaf is the one obtained from the total right derived
underlying-presheaf functor, rather than from an incorrectly assumed exact forgetful functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped RingedSiteCohomology

noncomputable section

universe u v

namespace RingedSite.Hom.modulePushforwardDerived

attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory

/-- Exact functors commute with derived homology.  Both directions descend
the kernel/cokernel comparison on complexes through the actual localization. -/
def exactDerivedHomologyFunctorIso
    {A B : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    [Category B] [Abelian B] [HasDerivedCategory B]
    (G : A ⥤ B) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (q : ℤ) :
    G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor B q ≅
      DerivedCategory.homologyFunctor A q ⋙ G := by
  letI : G.PreservesHomology := Functor.preservesHomologyOfExact G
  let e : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) q ≅
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) q ⋙ G :=
    NatIso.ofComponents (fun I ↦ (I.sc q).mapHomologyIso G)
      (fun a ↦ ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) q).map a) G)
  exact Localization.liftNatIso (DerivedCategory.Q (C := A))
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor B q)
    (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor A q ⋙ G)
    (G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor B q)
    (DerivedCategory.homologyFunctor A q ⋙ G)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight G.mapDerivedCategoryFactors (DerivedCategory.homologyFunctor B q) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (G.mapHomologicalComplex (ComplexShape.up ℤ))
        (DerivedCategory.homologyFunctorFactors B q) ≪≫ e ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors A q).symm G ≪≫
      Functor.associator _ _ _)

/-- Objectwise computation of the exact-functor homology comparison. -/
abbrev exactDerivedHomologyIso
    {A B : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    [Category B] [Abelian B] [HasDerivedCategory B]
    (G : A ⥤ B) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (L : DerivedCategory A) (q : ℤ) :
    (DerivedCategory.homologyFunctor B q).obj (G.mapDerivedCategory.obj L) ≅
      G.obj ((DerivedCategory.homologyFunctor A q).obj L) :=
  (exactDerivedHomologyFunctorIso G q).app L

section ModuleComparison

universe z w

variable {X Y : RingedSite.{u, v, w}} (f : RingedSite.Hom X Y)
variable [UnivLE.{max u v, z}]

local instance modulePresheaf_hasDerivedCategory
    {C : Type*} [Category C] (R : Cᵒᵖ ⥤ RingCat.{w}) :
    HasDerivedCategory (PresheafOfModules.{z} R) :=
  HasDerivedCategory.standard (PresheafOfModules.{z} R)

/-- Presheaf direct image is additive: its maps are the original component maps
with their scalars restricted by the structure morphism. -/
local instance modulePresheafPushforward_additive :
    (PresheafOfModules.pushforward.{z} f.structureSheafMap.hom).Additive where
  map_add := by intros; rfl

/-- Direct image of module presheaves is exact, unlike direct image of sheaves.
Limits are computed componentwise and restriction of scalars preserves them. -/
local instance modulePresheafPushforward_preservesFiniteLimits :
    PreservesFiniteLimits (PresheafOfModules.pushforward.{z} f.structureSheafMap.hom) where
  preservesFiniteLimits J _ _ :=
    { preservesLimit := { preserves := fun hc ↦ ⟨by
        apply PresheafOfModules.evaluationJointlyReflectsLimits
        intro U
        exact isLimitOfPreserves
          (PresheafOfModules.evaluation X.structureSheaf.obj (f.base.op.obj U) ⋙
            ModuleCat.restrictScalars (f.structureSheafMap.hom.app U).hom) hc⟩ } }

/-- Colimits too are computed componentwise; restriction of scalars preserves
finite colimits of modules. -/
local instance modulePresheafPushforward_preservesFiniteColimits :
    PreservesFiniteColimits (PresheafOfModules.pushforward.{z} f.structureSheafMap.hom) where
  preservesFiniteColimits J _ _ :=
    { preservesColimit := { preserves := fun hc ↦ ⟨by
        apply PresheafOfModules.evaluationJointlyReflectsColimits
        intro U
        exact isColimitOfPreserves
          (PresheafOfModules.evaluation X.structureSheaf.obj (f.base.op.obj U) ⋙
            ModuleCat.restrictScalars (f.structureSheafMap.hom.app U).hom) hc⟩ } }

variable [IsGrothendieckAbelian.{z} (ModuleCat.{z} X)]
variable [IsGrothendieckAbelian.{z} (ModuleCat.{z} Y)]
variable [Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)]

set_option backward.isDefEq.respectTransparency false in
/-- The module-valued Leray arrow on actual K-injective models.  It is the
specified target augmentation, with the target structure-presheaf action kept. -/
def modulePresheafComparison :
    Functor.KInjectiveModel.derived (SheafOfModules.forget.{z} X.structureSheaf) ⋙
        (PresheafOfModules.pushforward.{z} f.structureSheafMap.hom).mapDerivedCategory ⟶
      modulePushforwardDerived.{z} f ⋙
        Functor.KInjectiveModel.derived (SheafOfModules.forget.{z} Y.structureSheaf) := by
  let P : PresheafOfModules.{z} X.structureSheaf.obj ⥤
      PresheafOfModules.{z} Y.structureSheaf.obj :=
    PresheafOfModules.pushforward.{z} f.structureSheafMap.hom
  letI : P.Additive := modulePresheafPushforward_additive f
  letI : PreservesFiniteLimits P := modulePresheafPushforward_preservesFiniteLimits f
  letI : PreservesFiniteColimits P := modulePresheafPushforward_preservesFiniteColimits f
  let e : SheafOfModules.forget.{z} X.structureSheaf ⋙ P ≅
      modulePushforward.{z} f ⋙ SheafOfModules.forget.{z} Y.structureSheaf := Iso.refl _
  exact (Functor.KInjectiveModel.postcomposeIso
      (SheafOfModules.forget.{z} X.structureSheaf) P).hom ≫
    (Functor.KInjectiveModel.mapIso _ e).hom ≫
    Functor.KInjectiveModel.compositionComparison (modulePushforward.{z} f)
      (SheafOfModules.forget.{z} Y.structureSheaf) ≫
    (Functor.isoWhiskerRight (modulePushforwardDerivedIsoKInjective.{z} f).symm
      (Functor.KInjectiveModel.derived (SheafOfModules.forget.{z} Y.structureSheaf))).hom

/-- Unbounded Leray acyclicity for the specified module-presheaf comparison. -/
theorem modulePresheafComparison_isIso : IsIso (modulePresheafComparison f) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- The module-valued Leray isomorphism, retaining all restriction maps. -/
def moduleCohomologyPresheafIso (K : ModuleDerived.{z} X) (q : ℤ) :
    (PresheafOfModules.pushforward.{z} f.structureSheafMap.hom).obj
        (ModuleDerived.moduleCohomologyPresheaf.{z} X K q) ≅
      ModuleDerived.moduleCohomologyPresheaf.{z} Y
        ((modulePushforwardDerived.{z} f).obj K) q := by
  letI := HasDerivedCategory.standard (PresheafOfModules.{z} X.structureSheaf.obj)
  letI := HasDerivedCategory.standard (PresheafOfModules.{z} Y.structureSheaf.obj)
  letI := modulePresheafComparison_isIso f
  exact (exactDerivedHomologyIso
      (PresheafOfModules.pushforward.{z} f.structureSheafMap.hom)
      ((Functor.KInjectiveModel.derived (SheafOfModules.forget.{z} X.structureSheaf)).obj K)
      q).symm ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso
      ((asIso (modulePresheafComparison f)).app K)

/-- The module comparison commutes with restrictions, with the target action
transported along the corresponding structure-ring map. -/
theorem moduleCohomologyPresheafIso_restriction
    (K : ModuleDerived.{z} X) (q : ℤ) {U V : Y.carrierᵒᵖ} (i : U ⟶ V) :
    ((PresheafOfModules.pushforward.{z} f.structureSheafMap.hom).obj
        (ModuleDerived.moduleCohomologyPresheaf.{z} X K q)).map i ≫
      (ModuleCat.restrictScalars (Y.structureSheaf.obj.map i).hom).map
        ((moduleCohomologyPresheafIso f K q).hom.app V) =
    (moduleCohomologyPresheafIso f K q).hom.app U ≫
      (ModuleDerived.moduleCohomologyPresheaf.{z} Y
        ((modulePushforwardDerived.{z} f).obj K) q).map i :=
  (moduleCohomologyPresheafIso f K q).hom.naturality i

set_option backward.isDefEq.respectTransparency false in
/-- The module-valued sheafification comparison on the source model. Its inverse
uses exact sheafification and the reflective counit, independently of Leray
acyclicity on the target. -/
def moduleSheafificationPushforwardCohomologyIso
    [HasSheafify Y.siteTopology AddCommGrpCat.{z}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]
    (K : ModuleDerived.{z} X) (q : ℤ) :
    (PresheafOfModules.sheafification (𝟙 Y.structureSheaf.obj)).obj
        ((PresheafOfModules.pushforward.{z} f.structureSheafMap.hom).obj
          (ModuleDerived.moduleCohomologyPresheaf.{z} X K q)) ≅
      ModuleDerived.cohomologySheaf.{z} Y ((modulePushforwardDerived.{z} f).obj K) q := by
  let F := SheafOfModules.forget.{z} X.structureSheaf
  let P := PresheafOfModules.pushforward.{z} f.structureSheafMap.hom
  let S := PresheafOfModules.sheafification.{z} (𝟙 Y.structureSheaf.obj)
  let G := modulePushforward.{z} f
  let U := SheafOfModules.forget.{z} Y.structureSheaf
  letI := HasDerivedCategory.standard (PresheafOfModules.{z} X.structureSheaf.obj)
  letI := HasDerivedCategory.standard (PresheafOfModules.{z} Y.structureSheaf.obj)
  letI : P.Additive := modulePresheafPushforward_additive f
  letI : PreservesFiniteLimits P := modulePresheafPushforward_preservesFiniteLimits f
  letI : PreservesFiniteColimits P := modulePresheafPushforward_preservesFiniteColimits f
  letI : S.Additive := Functor.additive_of_preserves_binary_products S
  let eU : U ⋙ S ≅ 𝟭 (ModuleCat.{z} Y) :=
    Functor.isoWhiskerRight
      ((Functor.rightUnitor U).symm ≪≫ Functor.isoWhiskerLeft U
        (PresheafOfModules.Restriction.idIso Y.structureSheaf.obj)) S ≪≫
      asIso (PresheafOfModules.sheafificationAdjunction
        (𝟙 Y.structureSheaf.obj)).counit
  let e : (F ⋙ P) ⋙ S ≅ G :=
    Functor.associator G U S ≪≫ Functor.isoWhiskerLeft G eU ≪≫ Functor.rightUnitor G
  let d : S.mapDerivedCategory.obj
      (P.mapDerivedCategory.obj ((Functor.KInjectiveModel.derived F).obj K)) ≅
      (modulePushforwardDerived f).obj K :=
    S.mapDerivedCategory.mapIso ((Functor.KInjectiveModel.postcomposeIso F P).app K) ≪≫
    (Functor.KInjectiveModel.postcomposeIso (F ⋙ P) S).app K ≪≫
    (Functor.KInjectiveModel.mapIso _ e).app K ≪≫
    ((modulePushforwardDerivedIsoKInjective f).app K).symm
  exact S.mapIso (exactDerivedHomologyIso P
      ((Functor.KInjectiveModel.derived F).obj K) q).symm ≪≫
    (exactDerivedHomologyIso S
      (P.mapDerivedCategory.obj ((Functor.KInjectiveModel.derived F).obj K)) q).symm ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso d

end ModuleComparison

/-- The Leray comparison retains the target structure-presheaf action, using the
ring morphism of `f` for restriction of scalars. -/
@[stacks 0D6I "module-valued cohomology presheaf comparison"]
theorem moduleCohomologyPresheaf_isomorphic.{z, w}
    {X Y : RingedSite.{u, v, w}} (f : RingedSite.Hom X Y)
    [UnivLE.{max u v, z}]
    [IsGrothendieckAbelian.{z} (ModuleCat.{z} X)]
    [IsGrothendieckAbelian.{z} (ModuleCat.{z} Y)]
    [Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)]
    (K : ModuleDerived.{z} X) (q : ℤ) :
    IsIsomorphic
      ((PresheafOfModules.pushforward.{z} f.structureSheafMap.hom).obj
        (ModuleDerived.moduleCohomologyPresheaf.{z} X K q))
      (ModuleDerived.moduleCohomologyPresheaf.{z} Y
        ((modulePushforwardDerived.{z} f).obj K) q) :=
  ⟨moduleCohomologyPresheafIso f K q⟩

/-- Lemma 21.20.6 (0D6I) in `𝒪_Y`-modules: sheafifying the pushed-forward
module-valued cohomology presheaf recovers the cohomology module sheaf of `Rf_*K`. -/
@[stacks 0D6I "module-valued sheafification of derived direct-image cohomology"]
theorem moduleCohomologySheafification_isomorphic.{z, w}
    {X Y : RingedSite.{u, v, w}} (f : RingedSite.Hom X Y)
    [UnivLE.{max u v, z}]
    [IsGrothendieckAbelian.{z} (ModuleCat.{z} X)]
    [IsGrothendieckAbelian.{z} (ModuleCat.{z} Y)]
    [Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)]
    [HasSheafify Y.siteTopology AddCommGrpCat.{z}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]
    (K : ModuleDerived.{z} X) (q : ℤ) :
    IsIsomorphic
      ((PresheafOfModules.sheafification (𝟙 Y.structureSheaf.obj)).obj
        ((PresheafOfModules.pushforward.{z} f.structureSheafMap.hom).obj
          (ModuleDerived.moduleCohomologyPresheaf.{z} X K q)))
      (ModuleDerived.cohomologySheaf.{z} Y ((modulePushforwardDerived.{z} f).obj K) q) := by
  exact ⟨moduleSheafificationPushforwardCohomologyIso f K q⟩

section AdditiveComparison

universe z w κX κY

variable {X Y : RingedSite.{u, v, w}} (f : RingedSite.Hom X Y)
variable [UnivLE.{max u v, z}]
variable [IsGrothendieckAbelian.{κX} (ModuleCat.{z} X)]
variable [hYGrothendieck : IsGrothendieckAbelian.{κY} (ModuleCat.{z} Y)]
variable [Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived f) (ModuleQis X)]

/-- The actual derived Leray map: apply the target K-injective augmentation to the
pushforward of the source model, and transport by the specified universal units.
No acyclicity assertion is needed to define this forward map. -/
def underlyingPresheafComparison :
    ModuleDerived.underlyingPresheafDerived.{z} X ⋙
        ((Functor.whiskeringLeft _ _ AddCommGrpCat.{z}).obj f.base.op).mapDerivedCategory ⟶
      modulePushforwardDerived.{z} f ⋙ ModuleDerived.underlyingPresheafDerived.{z} Y := by
  let P := (Functor.whiskeringLeft _ _ AddCommGrpCat.{z}).obj f.base.op
  let e : ModuleDerived.underlyingPresheafFunctor X ⋙ P ≅
      modulePushforward f ⋙ ModuleDerived.underlyingPresheafFunctor Y := Iso.refl _
  exact (Functor.isoWhiskerRight
      (Functor.KInjectiveModel.totalRightDerivedIso
        (ModuleDerived.underlyingPresheafFunctor X)).symm P.mapDerivedCategory).hom ≫
    (Functor.KInjectiveModel.postcomposeIso
      (ModuleDerived.underlyingPresheafFunctor X) P).hom ≫
    (Functor.KInjectiveModel.mapIso _ e).hom ≫
    Functor.KInjectiveModel.compositionComparison (modulePushforward f)
      (ModuleDerived.underlyingPresheafFunctor Y) ≫
    (Functor.isoWhiskerRight (modulePushforwardDerivedIsoKInjective f).symm
      (Functor.KInjectiveModel.derived (ModuleDerived.underlyingPresheafFunctor Y))).hom ≫
    (Functor.isoWhiskerLeft (modulePushforwardDerived f)
      (Functor.KInjectiveModel.totalRightDerivedIso
        (ModuleDerived.underlyingPresheafFunctor Y))).hom

/-- Unbounded Leray acyclicity for the specified augmentation comparison.
This is the sole invertibility obligation for the additive presheaf comparison. -/
theorem underlyingPresheafComparison_isIso : IsIso (underlyingPresheafComparison f) := sorry

/-- The additive Leray map on cohomology, constructed before any invertibility
assertion. It is homology of the actual replacement augmentation, transported by
exact precomposition. In particular this forward map needs no selected inverse. -/
def cohomologyPresheafComparison (K : ModuleDerived.{z} X) (q : ℤ) :
    f.base.op ⋙ 𝓗'[q](X, K) ⟶ 𝓗'[q](Y, (modulePushforwardDerived f).obj K) :=
  (exactDerivedHomologyIso
      ((Functor.whiskeringLeft _ _ AddCommGrpCat.{z}).obj f.base.op)
      ((ModuleDerived.underlyingPresheafDerived.{z} X).obj K) q).inv ≫
    (DerivedCategory.homologyFunctor _ q).map ((underlyingPresheafComparison f).app K)

/-- The forward Leray map commutes with all restrictions on the target site. -/
@[reassoc]
theorem cohomologyPresheafComparison_restriction (K : ModuleDerived.{z} X) (q : ℤ)
    {U V : Y.carrierᵒᵖ} (i : U ⟶ V) :
    (f.base.op ⋙ 𝓗'[q](X, K)).map i ≫ (cohomologyPresheafComparison f K q).app V =
      (cohomologyPresheafComparison f K q).app U ≫
        (𝓗'[q](Y, (modulePushforwardDerived f).obj K)).map i :=
  (cohomologyPresheafComparison f K q).naturality i

/-- The specified additive Leray isomorphism, as an isomorphism of presheaves.
Its components consequently commute with every restriction in the target site. -/
def cohomologyPresheafIso (K : ModuleDerived.{z} X) (q : ℤ) :
    f.base.op ⋙ 𝓗'[q](X, K) ≅ 𝓗'[q](Y, (modulePushforwardDerived f).obj K) := by
  letI := underlyingPresheafComparison_isIso f
  exact (exactDerivedHomologyIso
      ((Functor.whiskeringLeft _ _ AddCommGrpCat.{z}).obj f.base.op)
      ((ModuleDerived.underlyingPresheafDerived.{z} X).obj K) q).symm ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso
      ((asIso (underlyingPresheafComparison f)).app K)

/-- The isomorphism upgrades the previously specified forward map. -/
@[simp]
theorem cohomologyPresheafIso_hom (K : ModuleDerived.{z} X) (q : ℤ) :
    (cohomologyPresheafIso f K q).hom = cohomologyPresheafComparison f K q := rfl

/-- Restriction naturality is in the site variable, rather than just in the
coefficient object of the derived category. -/
theorem cohomologyPresheafIso_restriction (K : ModuleDerived.{z} X) (q : ℤ)
    {U V : Y.carrierᵒᵖ} (i : U ⟶ V) :
    (f.base.op ⋙ 𝓗'[q](X, K)).map i ≫ (cohomologyPresheafIso f K q).hom.app V =
      (cohomologyPresheafIso f K q).hom.app U ≫
        (𝓗'[q](Y, (modulePushforwardDerived f).obj K)).map i :=
  (cohomologyPresheafIso f K q).hom.naturality i

/-- The same square for nested restrictions. -/
theorem cohomologyPresheafIso_restriction_comp (K : ModuleDerived.{z} X) (q : ℤ)
    {U V W : Y.carrierᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) :
    (f.base.op ⋙ 𝓗'[q](X, K)).map i ≫
        (f.base.op ⋙ 𝓗'[q](X, K)).map j ≫
          (cohomologyPresheafIso f K q).hom.app W =
      (cohomologyPresheafIso f K q).hom.app U ≫
        (𝓗'[q](Y, (modulePushforwardDerived f).obj K)).map i ≫
          (𝓗'[q](Y, (modulePushforwardDerived f).obj K)).map j := by
  simpa only [Functor.map_comp, Category.assoc] using
    cohomologyPresheafIso_restriction f K q (i ≫ j)

/-- Identity restriction specializes the same naturality square. -/
theorem cohomologyPresheafIso_restriction_id (K : ModuleDerived.{z} X) (q : ℤ)
    (U : Y.carrierᵒᵖ) :
    (f.base.op ⋙ 𝓗'[q](X, K)).map (𝟙 U) ≫
        (cohomologyPresheafIso f K q).hom.app U =
      (cohomologyPresheafIso f K q).hom.app U ≫
        (𝓗'[q](Y, (modulePushforwardDerived f).obj K)).map (𝟙 U) :=
  cohomologyPresheafIso_restriction f K q (𝟙 U)

set_option backward.isDefEq.respectTransparency false in
/-- Sheafification of the source model computes pushforward cohomology directly.
Only exact postcomposition and the reflective sheafification counit are used;
no inverse to the unbounded Leray comparison enters this construction. -/
def sheafificationPushforwardCohomologyIso
    [HasSheafify Y.siteTopology AddCommGrpCat.{z}]
    (K : ModuleDerived.{z} X) (q : ℤ) :
    (presheafToSheaf Y.siteTopology AddCommGrpCat.{z}).obj
        (f.base.op ⋙ ModuleDerived.cohomologyPresheaf.{z} X K q) ≅
      ModuleDerived.underlyingCohomologySheaf.{z} Y
        ((modulePushforwardDerived.{z} f).obj K) q := by
  letI := HasDerivedCategory.standard (Sheaf Y.siteTopology AddCommGrpCat.{z})
  let F := ModuleDerived.underlyingPresheafFunctor.{z} X
  let P := (Functor.whiskeringLeft _ _ AddCommGrpCat.{z}).obj f.base.op
  let S := presheafToSheaf Y.siteTopology AddCommGrpCat.{z}
  let G := modulePushforward.{z} f
  let U := ModuleDerived.underlyingSheafFunctor.{z} Y
  let V := sheafToPresheaf Y.siteTopology AddCommGrpCat.{z}
  letI : PreservesFiniteColimits U :=
    ModuleDerived.underlyingSheafFunctor_preservesFiniteColimits Y
  letI : S.Additive := Functor.additive_of_preserves_binary_products S
  let e : (F ⋙ P) ⋙ S ≅ G ⋙ U :=
    Functor.associator G (U ⋙ V) S ≪≫
      Functor.isoWhiskerLeft G
        (Functor.associator U V S ≪≫
          Functor.isoWhiskerLeft U
            (asIso (sheafificationAdjunction Y.siteTopology AddCommGrpCat.{z}).counit) ≪≫
          Functor.rightUnitor U)
  let d : S.mapDerivedCategory.obj
      (P.mapDerivedCategory.obj ((ModuleDerived.underlyingPresheafDerived X).obj K)) ≅
      U.mapDerivedCategory.obj ((modulePushforwardDerived f).obj K) :=
    S.mapDerivedCategory.mapIso
      (P.mapDerivedCategory.mapIso ((Functor.KInjectiveModel.totalRightDerivedIso F).app K).symm) ≪≫
    S.mapDerivedCategory.mapIso ((Functor.KInjectiveModel.postcomposeIso F P).app K) ≪≫
    (Functor.KInjectiveModel.postcomposeIso (F ⋙ P) S).app K ≪≫
    (Functor.KInjectiveModel.mapIso _ e).app K ≪≫
    ((Functor.KInjectiveModel.postcomposeIso G U).app K).symm ≪≫
    U.mapDerivedCategory.mapIso ((modulePushforwardDerivedIsoKInjective f).app K).symm
  exact S.mapIso (exactDerivedHomologyIso P
      ((ModuleDerived.underlyingPresheafDerived X).obj K) q).symm ≪≫
    (exactDerivedHomologyIso S
      (P.mapDerivedCategory.obj ((ModuleDerived.underlyingPresheafDerived X).obj K)) q).symm ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso d ≪≫
    exactDerivedHomologyIso U ((modulePushforwardDerived f).obj K) q

include hYGrothendieck in
/-- Sheafification of the specified additive Leray comparison. The module and
Grothendieck witness universes are retained explicitly, so this also applies to
the native opens-site models without changing the legacy interface below. -/
theorem sheafification_cohomologyPresheaf_isomorphic
    [HasSheafify Y.siteTopology AddCommGrpCat.{z}]
    (K : ModuleDerived.{z} X) (q : ℤ) :
    IsIsomorphic
      ((presheafToSheaf Y.siteTopology AddCommGrpCat.{z}).obj
        (f.base.op ⋙ ModuleDerived.cohomologyPresheaf.{z} X K q))
      (ModuleDerived.underlyingCohomologySheaf.{z} Y
        ((modulePushforwardDerived.{z} f).obj K) q) := by
  exact ⟨sheafificationPushforwardCohomologyIso f K q⟩

end AdditiveComparison

variable {X Y : RingedSite.{u, v}} (f : RingedSite.Hom X Y)
variable [IsGrothendieckAbelian.{max u v} (ModuleCat X)]
variable [IsGrothendieckAbelian.{max u v} (ModuleCat Y)]
variable [Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived f) (ModuleQis X)]

/-- Restricting the cohomology presheaf of `K` along the underlying functor of `f` gives the
cohomology presheaf of its derived direct image. -/
@[stacks 0D6I "cohomology presheaf comparison"]
theorem cohomologyPresheaf_isomorphic (K : ModuleDerived X) (q : ℤ) :
    IsIsomorphic
      (f.base.op ⋙ 𝓗'[q](X, K))
      (𝓗'[q](Y, (modulePushforwardDerived f).obj K)) :=
  ⟨cohomologyPresheafIso f K q⟩

/-- Lemma 21.20.6 (0D6I): the underlying additive cohomology sheaf of a derived direct image is
the sheafification of the source cohomology presheaf restricted along the underlying functor. -/
@[stacks 0D6I]
theorem cohomologySheafification_isomorphic
    [HasSheafify Y.siteTopology AddCommGrpCat.{max u v}]
    (K : ModuleDerived X) (q : ℤ) :
    IsIsomorphic
      ((presheafToSheaf Y.siteTopology AddCommGrpCat.{max u v}).obj
        (f.base.op ⋙ 𝓗'[q](X, K)))
      (ModuleDerived.underlyingCohomologySheaf Y
        ((modulePushforwardDerived f).obj K) q) := by
  exact ⟨sheafificationPushforwardCohomologyIso f K q⟩

end RingedSite.Hom.modulePushforwardDerived
