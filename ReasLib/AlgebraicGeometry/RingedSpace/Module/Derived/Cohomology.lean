module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.ExactPrecomposition
public import ReasLib.CategoryTheory.Sites.Cohomology.SectionsComparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ordinary module cohomology on open subsets

This leaf supplies the comparison between module-valued cohomology obtained
from derived sections and ordinary cohomology of the underlying additive
sheaf. It is independent of a scheme structure or a base field.
-/

@[expose] public section

open CategoryTheory
open TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}
variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]
variable [HasInjectiveResolutions X.Modules]

-- These are the pointwise additive structures, pinned at this owner’s universe.
local instance : (moduleUnderlyingSheaf X).Additive := ⟨by intros; rfl⟩
local instance (U : Opens X.carrier) :
    (siteAbelianSectionsFunctor (Opens.grothendieckTopology X.carrier) U).Additive :=
  ⟨by intros; rfl⟩

/-- Before deriving, forgetting section scalars is taking sections of the additive sheaf. -/
noncomputable def moduleSectionsUnderlyingIso (U : Opens X.carrier) :
    moduleSectionsAsAbelianFunctor X U ≅
      moduleUnderlyingSheaf X ⋙
        siteAbelianSectionsFunctor (Opens.grothendieckTopology X.carrier) U :=
  Functor.isoWhiskerLeft (moduleUnderlyingSheaf X)
    (sheafSectionsNatIsoEvaluation
      (J := Opens.grothendieckTopology X.carrier) (A := AddCommGrpCat.{u}) (X := U)).symm

/-- The resolution comparison from module cohomology to additive-sheaf cohomology.
The exact forgetful functor maps the module resolution to an exact resolution;
`precompExactComparison` extends its augmentation into an additive injective resolution.
The last factor is the canonical sections-to-Ext comparison, not an object equality. -/
noncomputable def moduleCohomologyAtOpenForgetComparison
    (U : Opens X.carrier) (p : ℕ) :
    moduleCohomologyAtOpenFunctor X U p ⋙
        forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u} ⟶
      moduleUnderlyingSheaf X ⋙
        Sheaf.cohomologyAtObjectFunctor (Opens.grothendieckTopology X.carrier) U p := by
  letI : HasInjectiveResolutions
      (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}) :=
    @InjectiveResolution.instHasInjectiveResolutions _ _ _
      (CategoryTheory.AbelianSheaf.enoughInjectives
        (Opens.grothendieckTopology X.carrier))
  letI : HasInjectiveResolutions (X.carrier.Sheaf AddCommGrpCat.{u}) :=
    @InjectiveResolution.instHasInjectiveResolutions _ _ _
      (CategoryTheory.AbelianSheaf.enoughInjectives
        (Opens.grothendieckTopology X.carrier))
  let G := moduleUnderlyingSheaf X
  let S : X.carrier.Sheaf AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
    siteAbelianSectionsFunctor (Opens.grothendieckTopology X.carrier) U
  letI : G.Additive := ⟨by intros; rfl⟩
  letI : S.Additive := ⟨by intros; rfl⟩
  letI : CategoryTheory.Limits.PreservesFiniteLimits (moduleUnderlyingSheaf X) :=
    (SheafOfModules.toSheaf_exact X.ringCatSheaf).1
  letI : CategoryTheory.Limits.PreservesFiniteColimits (moduleUnderlyingSheaf X) :=
    (SheafOfModules.toSheaf_exact X.ringCatSheaf).2
  letI : (moduleUnderlyingSheaf X ⋙
      siteAbelianSectionsFunctor (Opens.grothendieckTopology X.carrier) U).Additive :=
    Functor.additive_of_iso (moduleSectionsUnderlyingIso U)
  exact
    (Functor.RightDerived.postcompIso (moduleSectionsEvaluationFunctor X U)
        (forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u}) p).inv ≫
      (NatIso.rightDerived (moduleSectionsUnderlyingIso U) p).hom ≫
      (Functor.RightDerived.precompExactComparison G S p) ≫
      (Functor.isoWhiskerLeft (moduleUnderlyingSheaf X)
        (SiteAbelianSectionsDerived.heterogeneousRightDerivedSectionsIso
          (Opens.grothendieckTopology X.carrier) U p).symm).hom

/-- The specified resolution comparison is invertible: module injectives are acyclic
for additive sections. Its inverse is the unique inverse of this particular map. -/
theorem moduleCohomologyAtOpenForgetComparison_isIso
    (U : Opens X.carrier) (p : ℕ) :
    IsIso (moduleCohomologyAtOpenForgetComparison U p) := sorry

/-- The canonical comparison, with the unique inverse of the specified forward map. -/
noncomputable def moduleCohomologyAtOpenForgetIso (U : Opens X.carrier) (p : ℕ) :
    moduleCohomologyAtOpenFunctor X U p ⋙
        forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u} ≅
      moduleUnderlyingSheaf X ⋙
        Sheaf.cohomologyAtObjectFunctor (Opens.grothendieckTopology X.carrier) U p := by
  letI := moduleCohomologyAtOpenForgetComparison_isIso U p
  exact asIso (moduleCohomologyAtOpenForgetComparison U p)

/-- The comparison is natural in the coefficient module. -/
theorem moduleCohomologyAtOpenForgetComparison_naturality
    (U : Opens X.carrier) (p : ℕ) {F G : X.Modules} (f : F ⟶ G) :
    (forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u}).map
        ((moduleCohomologyAtOpenFunctor X U p).map f) ≫
        (moduleCohomologyAtOpenForgetComparison U p).app G =
      (moduleCohomologyAtOpenForgetComparison U p).app F ≫
        (Sheaf.cohomologyAtObjectFunctor
          (Opens.grothendieckTopology X.carrier) U p).map
            ((moduleUnderlyingSheaf X).map f) :=
  (moduleCohomologyAtOpenForgetComparison U p).naturality f

/-- In degree zero the resolution comparison extends the identity on sections. -/
theorem moduleCohomologyAtOpenForgetComparison_zero
    (U : Opens X.carrier) (F : X.Modules) :
    (forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u}).map
        ((moduleSectionsEvaluationFunctor X U).toRightDerivedZero.app F) ≫
        (moduleCohomologyAtOpenForgetComparison U 0).app F =
      (moduleSectionsUnderlyingIso U).hom.app F ≫
        (siteAbelianSectionsFunctor (Opens.grothendieckTopology X.carrier) U).toRightDerivedZero.app
          ((moduleUnderlyingSheaf X).obj F) ≫
        (SiteAbelianSectionsDerived.heterogeneousRightDerivedSectionsIso
          (Opens.grothendieckTopology X.carrier) U 0).inv.app
            ((moduleUnderlyingSheaf X).obj F) := sorry

/-- Additive restriction on module cohomology is induced by the actual restriction
of sections before deriving. -/
noncomputable def moduleCohomologyAtOpenForgetRestriction
    {U V : Opens X.carrier} (h : U ≤ V) (p : ℕ) :
    moduleCohomologyAtOpenFunctor X V p ⋙
        forget₂ (ModuleCat (sectionsRingOnOpen X V)) AddCommGrpCat.{u} ⟶
      moduleCohomologyAtOpenFunctor X U p ⋙
        forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u} :=
  (Functor.RightDerived.postcompIso (moduleSectionsEvaluationFunctor X V)
      (forget₂ (ModuleCat (sectionsRingOnOpen X V)) AddCommGrpCat.{u}) p).inv ≫
    NatTrans.rightDerived
      ((moduleSectionsUnderlyingIso V).hom ≫
        Functor.whiskerLeft (moduleUnderlyingSheaf X)
          ((sheafSections (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}).map
            (CategoryTheory.homOfLE h).op) ≫
        (moduleSectionsUnderlyingIso U).inv) p ≫
    (Functor.RightDerived.postcompIso (moduleSectionsEvaluationFunctor X U)
      (forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u}) p).hom

/-- The comparison commutes with restriction to a smaller open subset. -/
theorem moduleCohomologyAtOpenForgetComparison_restriction
    {U V : Opens X.carrier} (h : U ≤ V) (F : X.Modules) (p : ℕ) :
    (moduleCohomologyAtOpenForgetRestriction h p).app F ≫
        (moduleCohomologyAtOpenForgetComparison U p).app F =
      (moduleCohomologyAtOpenForgetComparison V p).app F ≫
        (((moduleUnderlyingSheaf X).obj F).cohomologyPresheaf p).map
          (CategoryTheory.homOfLE h).op := sorry

/-- The forward map of the isomorphism is the specified resolution comparison. -/
@[simp]
theorem moduleCohomologyAtOpenForgetIso_hom (U : Opens X.carrier) (p : ℕ) :
    (moduleCohomologyAtOpenForgetIso U p).hom =
      moduleCohomologyAtOpenForgetComparison U p := rfl

/-- Forgetting the `Γ(U, 𝒪_X)`-module structure on module cohomology over an
open subset gives the cohomology object of the underlying additive sheaf up to
the canonical comparison isomorphism.  The two sides use independent
right-derived and Ext-based constructions, so their carriers are not asserted
to be definitionally equal. -/
@[stacks 01F1 "underlying module cohomology on an open"]
theorem moduleCohomologyAtOpenForget_obj_eq_underlyingSheafCohomology
    (U : Opens X.carrier) (F : X.Modules) (p : ℕ) :
    IsIsomorphic
      ((forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u}).obj
        (moduleCohomologyAtOpen U F p))
      (((moduleUnderlyingSheaf X).obj F).H' p U) := by
  exact ⟨(moduleCohomologyAtOpenForgetIso U p).app F⟩



end AlgebraicGeometry.RingedSpace
