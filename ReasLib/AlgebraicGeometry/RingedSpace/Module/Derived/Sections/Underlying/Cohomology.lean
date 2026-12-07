module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Underlying
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.InjectiveResolution
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded additive sections and Ext-based sheaf cohomology

The canonical target for additive comparisons is the bounded right-derived degree of additive
sections.  Mathlib's Ext-based `H'` remains available through theorem-level `IsIsomorphic`
companions; this file deliberately does not choose an arbitrary natural isomorphism from those
existence statements.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Underlying

variable {X : RingedSpace.{u}}
variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]
variable [HasInjectiveResolutions X.Modules]

/-- Ext-based cohomology of the underlying additive sheaf, evaluated on an open subset. -/
@[stacks 0D6J "Ext-based underlying cohomology on an open"]
abbrev cohomologyFunctor (U : Opens X.carrier) (p : ℕ) :
    X.Modules ⥤ AddCommGrpCat.{u} :=
  moduleUnderlyingSheaf X ⋙
    Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X.carrier) p ⋙
      (evaluation (Opens X.carrier)ᵒᵖ AddCommGrpCat.{u}).obj (op U)

/-- Ext-based cohomology of the underlying additive sheaf of a module. -/
@[stacks 0D6J "underlying module cohomology"]
abbrev cohomology (F : X.Modules) (p : ℕ) (U : Opens X.carrier) :
    AddCommGrpCat.{u} :=
  (cohomologyFunctor U p).obj F

/-- Global Ext-based cohomology of the underlying additive sheaf of a module. -/
@[stacks 0D6J "underlying module global cohomology"]
abbrev globalCohomology (F : X.Modules) (p : ℕ) : AddCommGrpCat.{u} :=
  cohomology F p ⊤

/-- The canonical bounded right-derived degree of additive sections represents Ext-based
cohomology of the underlying additive sheaf. -/
@[stacks 0D6J "bounded additive sections compute underlying sheaf cohomology"]
theorem boundedAb_isIsomorphic (U : Opens X.carrier) (p : ℕ) :
    IsIsomorphic
      (boundedAbCohomologyFunctor X U (p : ℤ))
      (cohomologyFunctor U p) := by
  exact ⟨Functor.RightDerived.Bounded.degree.degreeFunctorIsoRightDerived
      (moduleSectionsAsAbelianFunctor X U) p ≪≫
    Functor.RightDerived.postcompIso (moduleSectionsEvaluationFunctor X U)
      (forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u}) p ≪≫
    moduleCohomologyAtOpenForgetIso U p⟩

/-- Forgetting module structure on module-valued bounded cohomology represents Ext-based
cohomology of the underlying additive sheaf. -/
@[stacks 0D6J "forgotten bounded module cohomology computes underlying sheaf cohomology"]
theorem boundedModule_isIsomorphic (U : Opens X.carrier) (p : ℕ) :
    IsIsomorphic
      (Functor.RightDerived.Bounded.degree (moduleSectionsEvaluationFunctor X U) (p : ℤ) ⋙
        forgetFunctor X U)
      (cohomologyFunctor U p) := by
  exact ⟨Functor.isoWhiskerRight
      (Functor.RightDerived.Bounded.degree.degreeFunctorIsoRightDerived
        (moduleSectionsEvaluationFunctor X U) p) (forgetFunctor X U) ≪≫
    moduleCohomologyAtOpenForgetIso U p⟩

/-- The specified `Ext⁰ = Hom = sections` comparison, on any ringed space. -/
def degreeZeroIso (F : X.Modules) (U : Opens X.carrier) :
    cohomology F 0 U ≅ (moduleSectionsAsAbelianFunctor X U).obj F :=
  (Abelian.Ext.addEquiv₀.trans
    (GrothendieckTopology.FreeAbelianYoneda.homAddEquiv
      (Opens.grothendieckTopology X.carrier) U
      ((moduleUnderlyingSheaf X).obj F))).toAddCommGrpIso

/-- Ordinary additive right-derived sections, compared with `H′` by the specified
resolution map after forgetting scalars. This uses neither bounded degeneration nor
an isomorphism chosen from an existence proposition. -/
def ordinaryAbComparison (U : Opens X.carrier) (p : ℕ) :
    (moduleSectionsAsAbelianFunctor X U).rightDerived p ⟶ cohomologyFunctor U p :=
  (Functor.RightDerived.postcompIso (moduleSectionsEvaluationFunctor X U)
    (forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u}) p).hom ≫
      moduleCohomologyAtOpenForgetComparison U p

/-- The unique inverse of the existing specified resolution comparison. The only
invertibility input is `moduleCohomologyAtOpenForgetComparison_isIso`. -/
def ordinaryAbIso (U : Opens X.carrier) (p : ℕ) :
    (moduleSectionsAsAbelianFunctor X U).rightDerived p ≅ cohomologyFunctor U p :=
  Functor.RightDerived.postcompIso (moduleSectionsEvaluationFunctor X U)
    (forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u}) p ≪≫
      moduleCohomologyAtOpenForgetIso U p

@[simp]
theorem ordinaryAbIso_hom (U : Opens X.carrier) (p : ℕ) :
    (ordinaryAbIso U p).hom = ordinaryAbComparison U p := rfl

/-- Naturality of the ordinary right-derived to Ext comparison. -/
@[reassoc]
theorem ordinaryAbComparison_naturality (U : Opens X.carrier) (p : ℕ)
    {F G : X.Modules} (a : F ⟶ G) :
    ((moduleSectionsAsAbelianFunctor X U).rightDerived p).map a ≫
        (ordinaryAbComparison U p).app G =
      (ordinaryAbComparison U p).app F ≫ (cohomologyFunctor U p).map a :=
  (ordinaryAbComparison U p).naturality a

/-- The ordinary model is the homology of actual sections of the selected
injective resolution. This identification also fixes the direction of the comparison. -/
def ordinaryAbResolutionIso (U : Opens X.carrier) (F : X.Modules) (p : ℕ) :
    ((moduleSectionsAsAbelianFunctor X U).rightDerived p).obj F ≅
      (((moduleSectionsAsAbelianFunctor X U).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (injectiveResolution F).cocomplex).homology p :=
  (injectiveResolution F).isoRightDerivedObj (moduleSectionsAsAbelianFunctor X U) p

end AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Underlying
