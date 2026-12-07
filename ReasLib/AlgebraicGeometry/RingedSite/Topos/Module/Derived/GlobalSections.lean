module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Underlying
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.Sites.GlobalSections.Additive
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Additive
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Composition
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived global sections and morphisms of ringed topoi

The comparison in this file is presentation-independent: its input is an arbitrary
`RingedSite.ToposHom`.  Module structure is forgotten only after taking derived direct image, so
the result is the functorial abelian-group-valued form of derived global sections.
The final section retains module coefficients in the forward augmentation comparison
on the specified unbounded K-injective models.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uX vX uY vY w

namespace RingedSite.ToposHom.ModuleSections

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
  [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]

/-- Derived global sections of modules after forgetting to the underlying additive sheaf. -/
@[stacks 08J6 "abelian derived global sections of modules"]
noncomputable abbrev derivedGlobalSections
    (X : RingedSite.{uX, vX, w})
    [UnivLE.{max uX vX, w}]
    [HasSheafify X.siteTopology AddCommGrpCat.{w}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor X.siteTopology AddCommGrpCat.{w}]
    [IsGrothendieckAbelian (Sheaf X.siteTopology AddCommGrpCat.{w})] :
    RingedSite.Hom.ModuleDerived.{w} X ⥤ DerivedCategory AddCommGrpCat.{w} :=
  RingedSite.Hom.underlyingAbelianSheafDerived.{w} X ⋙
    Functor.RightDerived.Cochain.functor
      (Sheaf.Γ X.siteTopology AddCommGrpCat.{w})

/-- Remark 21.14.4 (08J6): for an arbitrary morphism `f` of site-presented ringed topoi,
derived global sections after `Rf_*` are functorially isomorphic to derived global sections on the
source after forgetting module structure. -/
@[stacks 08J6]
theorem pushforward_isomorphic
    (f : RingedSite.ToposHom X Y)
    [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
    [f.HasModulePushforwardDerived]
    [HasSheafify X.siteTopology AddCommGrpCat.{w}]
    [HasSheafify Y.siteTopology AddCommGrpCat.{w}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor X.siteTopology AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor Y.siteTopology AddCommGrpCat.{w}]
    [IsGrothendieckAbelian (RingedSite.ModuleCat.{w} X)]
    [IsGrothendieckAbelian (Sheaf X.siteTopology AddCommGrpCat.{w})]
    [IsGrothendieckAbelian (Sheaf Y.siteTopology AddCommGrpCat.{w})] :
    IsIsomorphic
      (f.modulePushforwardDerived ⋙ derivedGlobalSections Y)
      (derivedGlobalSections X) := sorry

end RingedSite.ToposHom.ModuleSections

namespace RingedSite.ToposHom.ModuleSections

-- Use the canonical module localization and the existing additive section/direct-image laws.
attribute [local instance] Hom.moduleCat_hasDerivedCategory
  Hom.moduleGlobalSectionsFunctor_additive ToposHom.modulePushforward_additive

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
  [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{uY, w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [IsGrothendieckAbelian (RingedSite.ModuleCat.{w} X)]
  [IsGrothendieckAbelian (RingedSite.ModuleCat.{w} Y)]

/-- The module-valued forward comparison on the specified unbounded models.
Its coefficient ring is `Γ(Y, 𝒪_Y)` and its map is the actual target augmentation.
No preservation of K-injectives by module direct image is required. -/
def moduleSectionsModelComparison (f : RingedSite.ToposHom X Y) :
    Functor.KInjectiveModel.derived
        (f.modulePushforward ⋙ Hom.moduleGlobalSectionsFunctor.{w} Y) ⟶
      Functor.KInjectiveModel.derived f.modulePushforward ⋙
        Functor.KInjectiveModel.derived (Hom.moduleGlobalSectionsFunctor.{w} Y) :=
  Functor.KInjectiveModel.compositionComparison f.modulePushforward
    (Hom.moduleGlobalSectionsFunctor.{w} Y)

/-- On an original complex this is the same specified augmentation comparison as in
`KInjectiveModel.compositionOnInput`, before asking whether it is invertible. -/
@[simp]
theorem moduleSectionsModelComparison_app (f : RingedSite.ToposHom X Y)
    (K : CochainComplex (RingedSite.ModuleCat.{w} X) ℤ) :
    (moduleSectionsModelComparison f).app (DerivedCategory.Q.obj K) =
      (Functor.KInjectiveModel.compositionComparisonOnCochains f.modulePushforward
        (Hom.moduleGlobalSectionsFunctor.{w} Y)).app K :=
  Functor.KInjectiveModel.compositionComparison_app _ _ K

/-- The ordinary sections isomorphism identifies the source model with the derived
ordinary composite, retaining restriction along the actual global-sections ring map. -/
def moduleSectionsSourceModelIso [UnivLE.{uX, w}] (f : RingedSite.ToposHom X Y) :
    Functor.KInjectiveModel.derived (Hom.moduleGlobalSectionsFunctor.{w} X) ⋙
        f.globalSectionsRestriction.mapDerivedCategory ≅
      Functor.KInjectiveModel.derived
        (f.modulePushforward ⋙ Hom.moduleGlobalSectionsFunctor.{w} Y) := by
  let F := Hom.moduleGlobalSectionsFunctor.{w} X ⋙ f.globalSectionsRestriction
  let G := f.modulePushforward ⋙ Hom.moduleGlobalSectionsFunctor.{w} Y
  letI : Localization.Lifting (DerivedCategory.Q (C := RingedSite.ModuleCat.{w} X))
      (HomologicalComplex.quasiIso (RingedSite.ModuleCat.{w} X) (ComplexShape.up ℤ))
      (Functor.KInjectiveModel.cochain F) (Functor.KInjectiveModel.derived F) :=
    ⟨Functor.KInjectiveModel.fac F⟩
  letI : Localization.Lifting (DerivedCategory.Q (C := RingedSite.ModuleCat.{w} X))
      (HomologicalComplex.quasiIso (RingedSite.ModuleCat.{w} X) (ComplexShape.up ℤ))
      (Functor.KInjectiveModel.cochain G) (Functor.KInjectiveModel.derived G) :=
    ⟨Functor.KInjectiveModel.fac G⟩
  exact Functor.KInjectiveModel.postcomposeIso (Hom.moduleGlobalSectionsFunctor.{w} X)
      f.globalSectionsRestriction ≪≫
    Localization.liftNatIso (DerivedCategory.Q (C := RingedSite.ModuleCat.{w} X))
      (HomologicalComplex.quasiIso (RingedSite.ModuleCat.{w} X) (ComplexShape.up ℤ))
      (Functor.KInjectiveModel.cochain F) (Functor.KInjectiveModel.cochain G)
      (Functor.KInjectiveModel.derived F) (Functor.KInjectiveModel.derived G)
      (Functor.isoWhiskerLeft
        (CochainComplex.KInjectiveResolution.Construction.replacement (RingedSite.ModuleCat.{w} X))
        (Functor.isoWhiskerRight
          (NatIso.mapHomologicalComplex f.moduleGlobalSectionsPushforwardIso.symm
            (ComplexShape.up ℤ)) DerivedCategory.Q))

/-- The scalar-restricted source model maps to iterated derived sections by the
ordinary sections isomorphism followed by the specified replacement augmentation. -/
def moduleSectionsPushforwardModelComparison [UnivLE.{uX, w}]
    (f : RingedSite.ToposHom X Y) :
    Functor.KInjectiveModel.derived (Hom.moduleGlobalSectionsFunctor.{w} X) ⋙
        f.globalSectionsRestriction.mapDerivedCategory ⟶
      Functor.KInjectiveModel.derived f.modulePushforward ⋙
        Functor.KInjectiveModel.derived (Hom.moduleGlobalSectionsFunctor.{w} Y) :=
  (moduleSectionsSourceModelIso f).hom ≫ moduleSectionsModelComparison f

end RingedSite.ToposHom.ModuleSections
