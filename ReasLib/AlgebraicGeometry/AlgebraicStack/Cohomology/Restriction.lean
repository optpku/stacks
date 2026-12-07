module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Ringed

/-!
# Cohomology under lisse-étale and flat-fppf restriction

Restriction preserves global and slice cohomology of abelian sheaves and
modules under the displayed endpoint hypotheses. `SmallCoefficients` supplies
original-coefficient global and specified-slice endpoints with output in
`u + 1`. The eight comparisons below use specified exact restriction maps;
the legacy smaller-output statements follow by changing only the Ext output
universe. The named invertibility obligations record the remaining proof debt.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Sheaf.CoefficientUniverse

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

namespace SmallCoefficients

open CategoryTheory.Sheaf.CoefficientUniverse

variable (X : GroupoidsOver S) [AlgebraicStack X]

/-- The specified global restriction map in every degree.
Only the output universe is enlarged; the input coefficient sheaf is unchanged. -/
def lisseEtaleCohomologyComparison (F : Sheaf (X.etaleTopology) AddCommGrpCat.{u}) (p : ℕ) :
    originalEtaleCohomology X F p ⟶
      originalLisseEtaleCohomology X
      (((lisseEtaleInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (lisseEtaleTopology X) (X.etaleTopology)).obj F) p :=
  originalRestrictionMap (X.etaleTopology) (lisseEtaleTopology X)
    (lisseEtaleInclusion X) F p

/-- Invertibility of this canonical lisseEtale global map. -/
theorem lisseEtaleCohomologyComparison_isIso (F : Sheaf (X.etaleTopology) AddCommGrpCat.{u}) (p : ℕ) :
    IsIso (lisseEtaleCohomologyComparison X F p) := by
  sorry

/-- The comparison iso has the already specified restriction map as its forward map. -/
def lisseEtaleCohomologyIso (F : Sheaf (X.etaleTopology) AddCommGrpCat.{u}) (p : ℕ) :
    originalEtaleCohomology X F p ≅
      originalLisseEtaleCohomology X
      (((lisseEtaleInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (lisseEtaleTopology X) (X.etaleTopology)).obj F) p := by
  letI := lisseEtaleCohomologyComparison_isIso X F p
  exact asIso (lisseEtaleCohomologyComparison X F p)

/-- The specified object-to-slice restriction map in every degree.
Only the output universe is enlarged; the input coefficient sheaf is unchanged. -/
def lisseEtaleCohomologyOverComparison (F : Sheaf (X.etaleTopology) AddCommGrpCat.{u}) (x : lisseEtaleSite X) (p : ℕ) :
    originalObjectCohomology (X.etaleTopology) F ((lisseEtaleInclusion X).obj x) p ⟶
      originalLisseEtaleCohomologyOver X
      (((lisseEtaleInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (lisseEtaleTopology X) (X.etaleTopology)).obj F) x p :=
  originalObjectRestrictionMap (X.etaleTopology) (lisseEtaleTopology X)
    (lisseEtaleInclusion X) F x p

/-- Invertibility of this canonical lisseEtale slice map. -/
theorem lisseEtaleCohomologyOverComparison_isIso (F : Sheaf (X.etaleTopology) AddCommGrpCat.{u}) (x : lisseEtaleSite X) (p : ℕ) :
    IsIso (lisseEtaleCohomologyOverComparison X F x p) := by
  sorry

/-- The comparison iso has the already specified restriction map as its forward map. -/
def lisseEtaleCohomologyOverIso (F : Sheaf (X.etaleTopology) AddCommGrpCat.{u}) (x : lisseEtaleSite X) (p : ℕ) :
    originalObjectCohomology (X.etaleTopology) F ((lisseEtaleInclusion X).obj x) p ≅
      originalLisseEtaleCohomologyOver X
      (((lisseEtaleInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (lisseEtaleTopology X) (X.etaleTopology)).obj F) x p := by
  letI := lisseEtaleCohomologyOverComparison_isIso X F x p
  exact asIso (lisseEtaleCohomologyOverComparison X F x p)

/-- The specified global restriction map in every degree.
Only the output universe is enlarged; the input coefficient sheaf is unchanged. -/
def flatFppfCohomologyComparison (F : Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u}) (p : ℕ) :
    originalFppfCohomology X F p ⟶
      originalFlatFppfCohomology X
      (((flatFppfInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (flatFppfTopology X) (inheritedFppfTopology X)).obj F) p :=
  originalRestrictionMap (inheritedFppfTopology X) (flatFppfTopology X)
    (flatFppfInclusion X) F p

/-- Invertibility of this canonical flatFppf global map. -/
theorem flatFppfCohomologyComparison_isIso (F : Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u}) (p : ℕ) :
    IsIso (flatFppfCohomologyComparison X F p) := by
  sorry

/-- The comparison iso has the already specified restriction map as its forward map. -/
def flatFppfCohomologyIso (F : Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u}) (p : ℕ) :
    originalFppfCohomology X F p ≅
      originalFlatFppfCohomology X
      (((flatFppfInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (flatFppfTopology X) (inheritedFppfTopology X)).obj F) p := by
  letI := flatFppfCohomologyComparison_isIso X F p
  exact asIso (flatFppfCohomologyComparison X F p)

/-- The specified object-to-slice restriction map in every degree.
Only the output universe is enlarged; the input coefficient sheaf is unchanged. -/
def flatFppfCohomologyOverComparison (F : Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u}) (x : flatFppfSite X) (p : ℕ) :
    originalObjectCohomology (inheritedFppfTopology X) F ((flatFppfInclusion X).obj x) p ⟶
      originalFlatFppfCohomologyOver X
      (((flatFppfInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (flatFppfTopology X) (inheritedFppfTopology X)).obj F) x p :=
  originalObjectRestrictionMap (inheritedFppfTopology X) (flatFppfTopology X)
    (flatFppfInclusion X) F x p

/-- Invertibility of this canonical flatFppf slice map. -/
theorem flatFppfCohomologyOverComparison_isIso (F : Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u}) (x : flatFppfSite X) (p : ℕ) :
    IsIso (flatFppfCohomologyOverComparison X F x p) := by
  sorry

/-- The comparison iso has the already specified restriction map as its forward map. -/
def flatFppfCohomologyOverIso (F : Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u}) (x : flatFppfSite X) (p : ℕ) :
    originalObjectCohomology (inheritedFppfTopology X) F ((flatFppfInclusion X).obj x) p ≅
      originalFlatFppfCohomologyOver X
      (((flatFppfInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (flatFppfTopology X) (inheritedFppfTopology X)).obj F) x p := by
  letI := flatFppfCohomologyOverComparison_isIso X F x p
  exact asIso (flatFppfCohomologyOverComparison X F x p)

/-! The corresponding comparisons between the faithful coefficient models. -/

/-- All-degree comparison between the faithful coefficient models. -/
def lisseEtaleLiftedCohomologyIso
    (F : Sheaf (X.etaleTopology) AddCommGrpCat.{u}) (p : ℕ) :
    etaleCohomology X F p ≅ lisseEtaleCohomology X
      (((lisseEtaleInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (lisseEtaleTopology X) (X.etaleTopology)).obj F) p :=
  (originalCohomologyLiftIso (X.etaleTopology) F p).symm ≪≫
    lisseEtaleCohomologyIso X F p ≪≫
      originalCohomologyLiftIso (lisseEtaleTopology X) (((lisseEtaleInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (lisseEtaleTopology X) (X.etaleTopology)).obj F) p

/-- The literal object-cohomology endpoint maps to the lifted model of the specified slice. -/
def lisseEtaleLiftedCohomologyOverIso
    (F : Sheaf (X.etaleTopology) AddCommGrpCat.{u}) (x : lisseEtaleSite X) (p : ℕ) :
    originalObjectCohomology (X.etaleTopology) F ((lisseEtaleInclusion X).obj x) p ≅
      lisseEtaleCohomologyOver X (((lisseEtaleInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (lisseEtaleTopology X) (X.etaleTopology)).obj F) x p :=
  lisseEtaleCohomologyOverIso X F x p ≪≫
    originalCohomologyOverLiftIso (lisseEtaleTopology X) (((lisseEtaleInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (lisseEtaleTopology X) (X.etaleTopology)).obj F) x p

/-- All-degree comparison between the faithful coefficient models. -/
def flatFppfLiftedCohomologyIso
    (F : Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u}) (p : ℕ) :
    fppfCohomology X F p ≅ flatFppfCohomology X
      (((flatFppfInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (flatFppfTopology X) (inheritedFppfTopology X)).obj F) p :=
  (originalCohomologyLiftIso (inheritedFppfTopology X) F p).symm ≪≫
    flatFppfCohomologyIso X F p ≪≫
      originalCohomologyLiftIso (flatFppfTopology X) (((flatFppfInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (flatFppfTopology X) (inheritedFppfTopology X)).obj F) p

/-- The literal object-cohomology endpoint maps to the lifted model of the specified slice. -/
def flatFppfLiftedCohomologyOverIso
    (F : Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u}) (x : flatFppfSite X) (p : ℕ) :
    originalObjectCohomology (inheritedFppfTopology X) F ((flatFppfInclusion X).obj x) p ≅
      flatFppfCohomologyOver X (((flatFppfInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (flatFppfTopology X) (inheritedFppfTopology X)).obj F) x p :=
  flatFppfCohomologyOverIso X F x p ≪≫
    originalCohomologyOverLiftIso (flatFppfTopology X) (((flatFppfInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (flatFppfTopology X) (inheritedFppfTopology X)).obj F) x p

end SmallCoefficients

/-- For an algebraic stack `X` and an abelian sheaf `F` on
`X.etaleTopology`, `H^p(X_étale, F)` agrees with
`H^p(X_lisse,étale, g⁻¹ F)`, where `g⁻¹` is restriction along
`lisseEtaleInclusion`. -/
theorem cohomology_lisseEtale (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify X.etaleTopology AddCommGrpCat.{u}]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.etaleTopology AddCommGrpCat.{u})]
    [HasExt.{u} (Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u})]
    (F : Sheaf X.etaleTopology AddCommGrpCat.{u}) (p : ℕ) :
    IsIsomorphic ((Sheaf.functorH X.etaleTopology p).obj F)
      ((Sheaf.functorH (lisseEtaleTopology X) p).obj
        (((lisseEtaleInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
            (lisseEtaleTopology X) X.etaleTopology).obj F)) := by
  let e := (SmallCoefficients.lisseEtaleCohomologyIso X F p).addCommGroupIsoToAddEquiv
  exact ⟨((originalCohomologyUniverseEquiv (X.etaleTopology) F p).symm.trans
    (e.trans (originalCohomologyUniverseEquiv (lisseEtaleTopology X)
      (((lisseEtaleInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (lisseEtaleTopology X) (X.etaleTopology)).obj F) p))).toAddCommGrpIso⟩

/-- For an algebraic stack `X`, an abelian sheaf `F` on
`X.etaleTopology`, and an object `x` of `lisseEtaleSite X`, `H^p(x, F)`
agrees with `H^p(X_lisse,étale / x, g⁻¹ F)`. -/
theorem cohomology_lisseEtale_over (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify X.etaleTopology AddCommGrpCat.{u}]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.etaleTopology AddCommGrpCat.{u})]
    [HasExt.{u} (Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u})]
    (x : lisseEtaleSite X)
    [HasSheafify ((lisseEtaleTopology X).over x) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf ((lisseEtaleTopology X).over x) AddCommGrpCat.{u})]
    (F : Sheaf X.etaleTopology AddCommGrpCat.{u}) (p : ℕ) :
    IsIsomorphic (F.H' p ((lisseEtaleInclusion X).obj x))
      ((Sheaf.functorH ((lisseEtaleTopology X).over x) p).obj
        ((((lisseEtaleInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
              (lisseEtaleTopology X) X.etaleTopology).obj F).over x)) := by
  let e := (SmallCoefficients.lisseEtaleCohomologyOverIso X F x p).addCommGroupIsoToAddEquiv
  exact ⟨((originalObjectCohomologyUniverseEquiv (X.etaleTopology) F ((lisseEtaleInclusion X).obj x) p).symm.trans
    (e.trans (originalCohomologyUniverseEquiv ((lisseEtaleTopology X).over x)
      ((((lisseEtaleInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (lisseEtaleTopology X) (X.etaleTopology)).obj F).over x) p))).toAddCommGrpIso⟩

/-- For an algebraic stack `X` and an abelian sheaf `F` on
`inheritedFppfTopology X`, `H^p(X_fppf, F)` agrees with
`H^p(X_flat,fppf, g⁻¹ F)`, where `g⁻¹` is restriction along
`flatFppfInclusion`. -/
theorem cohomology_flatFppf (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (inheritedFppfTopology X) AddCommGrpCat.{u}]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u})]
    [HasExt.{u} (Sheaf (flatFppfTopology X) AddCommGrpCat.{u})]
    (F : Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u}) (p : ℕ) :
    IsIsomorphic ((Sheaf.functorH (inheritedFppfTopology X) p).obj F)
      ((Sheaf.functorH (flatFppfTopology X) p).obj
        (((flatFppfInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
            (flatFppfTopology X) (inheritedFppfTopology X)).obj F)) := by
  let e := (SmallCoefficients.flatFppfCohomologyIso X F p).addCommGroupIsoToAddEquiv
  exact ⟨((originalCohomologyUniverseEquiv (inheritedFppfTopology X) F p).symm.trans
    (e.trans (originalCohomologyUniverseEquiv (flatFppfTopology X)
      (((flatFppfInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (flatFppfTopology X) (inheritedFppfTopology X)).obj F) p))).toAddCommGrpIso⟩

/-- For an algebraic stack `X`, an abelian sheaf `F` on
`inheritedFppfTopology X`, and an object `x` of `flatFppfSite X`, `H^p(x, F)`
agrees with `H^p(X_flat,fppf / x, g⁻¹ F)`. -/
theorem cohomology_flatFppf_over (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (inheritedFppfTopology X) AddCommGrpCat.{u}]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u})]
    [HasExt.{u} (Sheaf (flatFppfTopology X) AddCommGrpCat.{u})]
    (x : flatFppfSite X)
    [HasSheafify ((flatFppfTopology X).over x) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf ((flatFppfTopology X).over x) AddCommGrpCat.{u})]
    (F : Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u}) (p : ℕ) :
    IsIsomorphic (F.H' p ((flatFppfInclusion X).obj x))
      ((Sheaf.functorH ((flatFppfTopology X).over x) p).obj
        ((((flatFppfInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
              (flatFppfTopology X) (inheritedFppfTopology X)).obj F).over x)) := by
  let e := (SmallCoefficients.flatFppfCohomologyOverIso X F x p).addCommGroupIsoToAddEquiv
  exact ⟨((originalObjectCohomologyUniverseEquiv (inheritedFppfTopology X) F ((flatFppfInclusion X).obj x) p).symm.trans
    (e.trans (originalCohomologyUniverseEquiv ((flatFppfTopology X).over x)
      ((((flatFppfInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
        (flatFppfTopology X) (inheritedFppfTopology X)).obj F).over x) p))).toAddCommGrpIso⟩

/-- Restriction of étale `𝒪_X`-modules along the lisse-étale ringed morphism
does not change global cohomology. -/
theorem cohomology_lisseEtale_modules (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify X.etaleTopology AddCommGrpCat.{u}]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u,
      (lisseEtaleInclusion X).op.HasPointwiseRightKanExtension P]
    [(lisseEtaleTopology X).HasSheafCompose (forget RingCat.{u})]
    [X.etaleTopology.HasSheafCompose (forget RingCat.{u})]
    [HasSheafify X.etaleTopology (Type u)]
    [HasExt.{u} (Sheaf X.etaleTopology AddCommGrpCat.{u})]
    [HasExt.{u} (Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u})]
    (F : SheafOfModules.{u} (etaleStructureSheaf X)) (p : ℕ) :
    IsIsomorphic
      ((Sheaf.functorH X.etaleTopology p).obj
        ((SheafOfModules.toSheaf (etaleStructureSheaf X)).obj F))
      ((Sheaf.functorH (lisseEtaleTopology X) p).obj
        ((SheafOfModules.toSheaf (lisseEtaleStructureSheaf X)).obj
          ((lisseEtaleModulePullback X).obj F))) := by
  obtain ⟨e⟩ := cohomology_lisseEtale X
    ((SheafOfModules.toSheaf (etaleStructureSheaf X)).obj F) p
  let i := ((Functor.isoWhiskerRight (lisseEtaleModulePullbackIso X)
    (SheafOfModules.toSheaf (lisseEtaleStructureSheaf X))).app F) ≪≫
      ((SmallCoefficients.lisseEtaleModuleRestrictionForgetIso X).app F)
  exact ⟨e ≪≫ (Sheaf.functorH (lisseEtaleTopology X) p).mapIso i.symm⟩

/-- Restriction of étale `𝒪_X`-modules along the lisse-étale ringed morphism
does not change cohomology on `X_lisse,étale / x`. -/
theorem cohomology_lisseEtale_over_modules (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify X.etaleTopology AddCommGrpCat.{u}]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [HasSheafify (lisseEtaleTopology X) (Type u)]
    [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ Type u,
      (lisseEtaleInclusion X).op.HasPointwiseRightKanExtension P]
    [(lisseEtaleTopology X).HasSheafCompose (forget RingCat.{u})]
    [X.etaleTopology.HasSheafCompose (forget RingCat.{u})]
    [HasSheafify X.etaleTopology (Type u)]
    [HasExt.{u} (Sheaf X.etaleTopology AddCommGrpCat.{u})]
    [HasExt.{u} (Sheaf (lisseEtaleTopology X) AddCommGrpCat.{u})]
    (x : lisseEtaleSite X)
    [HasSheafify ((lisseEtaleTopology X).over x) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf ((lisseEtaleTopology X).over x) AddCommGrpCat.{u})]
    (F : SheafOfModules.{u} (etaleStructureSheaf X)) (p : ℕ) :
    IsIsomorphic
      (((SheafOfModules.toSheaf (etaleStructureSheaf X)).obj F).H' p
        ((lisseEtaleInclusion X).obj x))
      ((Sheaf.functorH ((lisseEtaleTopology X).over x) p).obj
        (((SheafOfModules.toSheaf (lisseEtaleStructureSheaf X)).obj
            ((lisseEtaleModulePullback X).obj F)).over x)) := by
  obtain ⟨e⟩ := cohomology_lisseEtale_over X x 
    ((SheafOfModules.toSheaf (etaleStructureSheaf X)).obj F) p
  let i := ((Functor.isoWhiskerRight (lisseEtaleModulePullbackIso X)
    (SheafOfModules.toSheaf (lisseEtaleStructureSheaf X))).app F) ≪≫
      ((SmallCoefficients.lisseEtaleModuleRestrictionForgetIso X).app F)
  exact ⟨e ≪≫ (Sheaf.functorH ((lisseEtaleTopology X).over x) p).mapIso
    (((Over.forget x).sheafPushforwardContinuous AddCommGrpCat.{u}
      ((lisseEtaleTopology X).over x) (lisseEtaleTopology X)).mapIso i.symm)⟩

/-- Restriction of fppf `𝒪_X`-modules along the flat-fppf ringed morphism
does not change global cohomology. -/
theorem cohomology_flatFppf_modules (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (inheritedFppfTopology X) AddCommGrpCat.{u}]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u,
      (flatFppfInclusion X).op.HasPointwiseRightKanExtension P]
    [(flatFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [HasExt.{u} (Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u})]
    [HasExt.{u} (Sheaf (flatFppfTopology X) AddCommGrpCat.{u})]
    (F : SheafOfModules.{u} (structureSheaf X)) (p : ℕ) :
    IsIsomorphic
      ((Sheaf.functorH (inheritedFppfTopology X) p).obj
        ((SheafOfModules.toSheaf (structureSheaf X)).obj F))
      ((Sheaf.functorH (flatFppfTopology X) p).obj
        ((SheafOfModules.toSheaf (flatFppfStructureSheaf X)).obj
          ((flatFppfModulePullback X).obj F))) := by
  obtain ⟨e⟩ := cohomology_flatFppf X
    ((SheafOfModules.toSheaf (structureSheaf X)).obj F) p
  let i := ((Functor.isoWhiskerRight (flatFppfModulePullbackIso X)
    (SheafOfModules.toSheaf (flatFppfStructureSheaf X))).app F) ≪≫
      ((SmallCoefficients.flatFppfModuleRestrictionForgetIso X).app F)
  exact ⟨e ≪≫ (Sheaf.functorH (flatFppfTopology X) p).mapIso i.symm⟩

/-- Restriction of fppf `𝒪_X`-modules along the flat-fppf ringed morphism
does not change cohomology on `X_flat,fppf / x`. -/
theorem cohomology_flatFppf_over_modules (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (inheritedFppfTopology X) AddCommGrpCat.{u}]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [HasSheafify (flatFppfTopology X) (Type u)]
    [∀ P : (flatFppfSite X)ᵒᵖ ⥤ Type u,
      (flatFppfInclusion X).op.HasPointwiseRightKanExtension P]
    [(flatFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [(inheritedFppfTopology X).HasSheafCompose (forget RingCat.{u})]
    [HasSheafify (inheritedFppfTopology X) (Type u)]
    [HasExt.{u} (Sheaf (inheritedFppfTopology X) AddCommGrpCat.{u})]
    [HasExt.{u} (Sheaf (flatFppfTopology X) AddCommGrpCat.{u})]
    (x : flatFppfSite X)
    [HasSheafify ((flatFppfTopology X).over x) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf ((flatFppfTopology X).over x) AddCommGrpCat.{u})]
    (F : SheafOfModules.{u} (structureSheaf X)) (p : ℕ) :
    IsIsomorphic
      (((SheafOfModules.toSheaf (structureSheaf X)).obj F).H' p
        ((flatFppfInclusion X).obj x))
      ((Sheaf.functorH ((flatFppfTopology X).over x) p).obj
        (((SheafOfModules.toSheaf (flatFppfStructureSheaf X)).obj
            ((flatFppfModulePullback X).obj F)).over x)) := by
  obtain ⟨e⟩ := cohomology_flatFppf_over X x 
    ((SheafOfModules.toSheaf (structureSheaf X)).obj F) p
  let i := ((Functor.isoWhiskerRight (flatFppfModulePullbackIso X)
    (SheafOfModules.toSheaf (flatFppfStructureSheaf X))).app F) ≪≫
      ((SmallCoefficients.flatFppfModuleRestrictionForgetIso X).app F)
  exact ⟨e ≪≫ (Sheaf.functorH ((flatFppfTopology X).over x) p).mapIso
    (((Over.forget x).sheafPushforwardContinuous AddCommGrpCat.{u}
      ((flatFppfTopology X).over x) (flatFppfTopology X)).mapIso i.symm)⟩

namespace SmallCoefficients

variable (X : GroupoidsOver S) [AlgebraicStack X]

/-- Étale module cohomology in the faithful coefficient model, with the given
module retained in its original universe. -/
abbrev etaleModuleCohomology
    (F : SheafOfModules.{u} (etaleStructureSheaf X)) (p : ℕ) :=
  etaleCohomology X ((SheafOfModules.toSheaf (etaleStructureSheaf X)).obj F) p

/-- Lisse-étale module cohomology uses the actual underlying original sheaf. -/
abbrev lisseEtaleModuleCohomology
    (F : SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (p : ℕ) :=
  lisseEtaleCohomology X ((SheafOfModules.toSheaf (lisseEtaleStructureSheaf X)).obj F) p

/-- The fppf module cohomology endpoint for an original module. -/
abbrev fppfModuleCohomology
    (F : SheafOfModules.{u} (structureSheaf X)) (p : ℕ) :=
  fppfCohomology X ((SheafOfModules.toSheaf (structureSheaf X)).obj F) p

/-- The flat-fppf module cohomology endpoint for an original module. -/
abbrev flatFppfModuleCohomology
    (F : SheafOfModules.{u} (flatFppfStructureSheaf X)) (p : ℕ) :=
  flatFppfCohomology X ((SheafOfModules.toSheaf (flatFppfStructureSheaf X)).obj F) p

/-- Localized source étale cohomology of the original underlying module sheaf. -/
abbrev etaleModuleCohomologyOver
    (F : SheafOfModules.{u} (etaleStructureSheaf X)) (x : X.total) (p : ℕ) :=
  etaleCohomologyOver X ((SheafOfModules.toSheaf (etaleStructureSheaf X)).obj F) x p

/-- Localized source fppf cohomology of the original underlying module sheaf. -/
abbrev fppfModuleCohomologyOver
    (F : SheafOfModules.{u} (structureSheaf X)) (x : X.total) (p : ℕ) :=
  fppfCohomologyOver X ((SheafOfModules.toSheaf (structureSheaf X)).obj F) x p

/-- Lisse-étale slice cohomology of the underlying sheaf of an original module. -/
abbrev lisseEtaleModuleCohomologyOver
    (F : SheafOfModules.{u} (lisseEtaleStructureSheaf X))
    (x : lisseEtaleSite X) (p : ℕ) :=
  lisseEtaleCohomologyOver X ((SheafOfModules.toSheaf (lisseEtaleStructureSheaf X)).obj F) x p

/-- Flat-fppf slice cohomology of the underlying sheaf of an original module. -/
abbrev flatFppfModuleCohomologyOver
    (F : SheafOfModules.{u} (flatFppfStructureSheaf X))
    (x : flatFppfSite X) (p : ℕ) :=
  flatFppfCohomologyOver X ((SheafOfModules.toSheaf (flatFppfStructureSheaf X)).obj F) x p

/-! Original module endpoints and the four canonical comparison entrances. -/

/-- Original module coefficients; only the derived output is in `u + 1`. -/
abbrev originalEtaleModuleCohomology
    (F : SheafOfModules.{u} (etaleStructureSheaf X)) (p : ℕ) :=
  originalEtaleCohomology X
    ((SheafOfModules.toSheaf (etaleStructureSheaf X)).obj F) p

/-- Original module coefficients; only the derived output is in `u + 1`. -/
abbrev originalEtaleModuleCohomologyOver
    (F : SheafOfModules.{u} (etaleStructureSheaf X)) (x : X.total)
    [HasSheafify ((X.etaleTopology).over x) AddCommGrpCat.{u}] (p : ℕ) :=
  originalEtaleCohomologyOver X
    ((SheafOfModules.toSheaf (etaleStructureSheaf X)).obj F) x p

/-- Original module coefficients; only the derived output is in `u + 1`. -/
abbrev originalLisseEtaleModuleCohomology
    (F : SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (p : ℕ) :=
  originalLisseEtaleCohomology X
    ((SheafOfModules.toSheaf (lisseEtaleStructureSheaf X)).obj F) p

/-- Original module coefficients; only the derived output is in `u + 1`. -/
abbrev originalLisseEtaleModuleCohomologyOver
    (F : SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (x : lisseEtaleSite X) (p : ℕ) :=
  originalLisseEtaleCohomologyOver X
    ((SheafOfModules.toSheaf (lisseEtaleStructureSheaf X)).obj F) x p

/-- Original module coefficients; only the derived output is in `u + 1`. -/
abbrev originalFppfModuleCohomology
    (F : SheafOfModules.{u} (structureSheaf X)) (p : ℕ) :=
  originalFppfCohomology X
    ((SheafOfModules.toSheaf (structureSheaf X)).obj F) p

/-- Original module coefficients; only the derived output is in `u + 1`. -/
abbrev originalFppfModuleCohomologyOver
    (F : SheafOfModules.{u} (structureSheaf X)) (x : X.total)
    [HasSheafify ((inheritedFppfTopology X).over x) AddCommGrpCat.{u}] (p : ℕ) :=
  originalFppfCohomologyOver X
    ((SheafOfModules.toSheaf (structureSheaf X)).obj F) x p

/-- Original module coefficients; only the derived output is in `u + 1`. -/
abbrev originalFlatFppfModuleCohomology
    (F : SheafOfModules.{u} (flatFppfStructureSheaf X)) (p : ℕ) :=
  originalFlatFppfCohomology X
    ((SheafOfModules.toSheaf (flatFppfStructureSheaf X)).obj F) p

/-- Original module coefficients; only the derived output is in `u + 1`. -/
abbrev originalFlatFppfModuleCohomologyOver
    (F : SheafOfModules.{u} (flatFppfStructureSheaf X)) (x : flatFppfSite X) (p : ℕ) :=
  originalFlatFppfCohomologyOver X
    ((SheafOfModules.toSheaf (flatFppfStructureSheaf X)).obj F) x p

/-- Module comparison via the actual underlying additive restriction square. -/
def lisseEtaleModuleCohomologyComparison (F : SheafOfModules.{u} (etaleStructureSheaf X)) (p : ℕ) :
    originalEtaleModuleCohomology X F p ⟶
      originalLisseEtaleModuleCohomology X
      ((lisseEtaleModuleRestriction X).obj F) p :=
  lisseEtaleCohomologyComparison X
    ((SheafOfModules.toSheaf (etaleStructureSheaf X)).obj F) p

/-- The module comparison uses the same specified map as its additive counterpart. -/
def lisseEtaleModuleCohomologyIso (F : SheafOfModules.{u} (etaleStructureSheaf X)) (p : ℕ) :
    originalEtaleModuleCohomology X F p ≅
      originalLisseEtaleModuleCohomology X
      ((lisseEtaleModuleRestriction X).obj F) p :=
  lisseEtaleCohomologyIso X
    ((SheafOfModules.toSheaf (etaleStructureSheaf X)).obj F) p

/-- Module comparison via the actual underlying additive restriction square. -/
def lisseEtaleModuleCohomologyOverComparison (F : SheafOfModules.{u} (etaleStructureSheaf X)) (x : lisseEtaleSite X) (p : ℕ) :
    CategoryTheory.Sheaf.CoefficientUniverse.originalObjectCohomology
      (X.etaleTopology) ((SheafOfModules.toSheaf (etaleStructureSheaf X)).obj F)
      ((lisseEtaleInclusion X).obj x) p ⟶
      originalLisseEtaleModuleCohomologyOver X
      ((lisseEtaleModuleRestriction X).obj F) x p :=
  lisseEtaleCohomologyOverComparison X
    ((SheafOfModules.toSheaf (etaleStructureSheaf X)).obj F) x p

/-- The module comparison uses the same specified map as its additive counterpart. -/
def lisseEtaleModuleCohomologyOverIso (F : SheafOfModules.{u} (etaleStructureSheaf X)) (x : lisseEtaleSite X) (p : ℕ) :
    CategoryTheory.Sheaf.CoefficientUniverse.originalObjectCohomology
      (X.etaleTopology) ((SheafOfModules.toSheaf (etaleStructureSheaf X)).obj F)
      ((lisseEtaleInclusion X).obj x) p ≅
      originalLisseEtaleModuleCohomologyOver X
      ((lisseEtaleModuleRestriction X).obj F) x p :=
  lisseEtaleCohomologyOverIso X
    ((SheafOfModules.toSheaf (etaleStructureSheaf X)).obj F) x p

/-- Module comparison via the actual underlying additive restriction square. -/
def flatFppfModuleCohomologyComparison (F : SheafOfModules.{u} (structureSheaf X)) (p : ℕ) :
    originalFppfModuleCohomology X F p ⟶
      originalFlatFppfModuleCohomology X
      ((flatFppfModuleRestriction X).obj F) p :=
  flatFppfCohomologyComparison X
    ((SheafOfModules.toSheaf (structureSheaf X)).obj F) p

/-- The module comparison uses the same specified map as its additive counterpart. -/
def flatFppfModuleCohomologyIso (F : SheafOfModules.{u} (structureSheaf X)) (p : ℕ) :
    originalFppfModuleCohomology X F p ≅
      originalFlatFppfModuleCohomology X
      ((flatFppfModuleRestriction X).obj F) p :=
  flatFppfCohomologyIso X
    ((SheafOfModules.toSheaf (structureSheaf X)).obj F) p

/-- Module comparison via the actual underlying additive restriction square. -/
def flatFppfModuleCohomologyOverComparison (F : SheafOfModules.{u} (structureSheaf X)) (x : flatFppfSite X) (p : ℕ) :
    CategoryTheory.Sheaf.CoefficientUniverse.originalObjectCohomology
      (inheritedFppfTopology X) ((SheafOfModules.toSheaf (structureSheaf X)).obj F)
      ((flatFppfInclusion X).obj x) p ⟶
      originalFlatFppfModuleCohomologyOver X
      ((flatFppfModuleRestriction X).obj F) x p :=
  flatFppfCohomologyOverComparison X
    ((SheafOfModules.toSheaf (structureSheaf X)).obj F) x p

/-- The module comparison uses the same specified map as its additive counterpart. -/
def flatFppfModuleCohomologyOverIso (F : SheafOfModules.{u} (structureSheaf X)) (x : flatFppfSite X) (p : ℕ) :
    CategoryTheory.Sheaf.CoefficientUniverse.originalObjectCohomology
      (inheritedFppfTopology X) ((SheafOfModules.toSheaf (structureSheaf X)).obj F)
      ((flatFppfInclusion X).obj x) p ≅
      originalFlatFppfModuleCohomologyOver X
      ((flatFppfModuleRestriction X).obj F) x p :=
  flatFppfCohomologyOverIso X
    ((SheafOfModules.toSheaf (structureSheaf X)).obj F) x p

end SmallCoefficients

end AlgebraicGeometry.AlgebraicStack
