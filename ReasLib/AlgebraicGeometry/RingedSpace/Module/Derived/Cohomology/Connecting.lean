module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Independent connecting morphisms for module cohomology

The module boundary is the homology boundary of an actual degreewise split
injective horseshoe. The additive boundary is Yoneda composition with the
extension class of the underlying short exact sequence. Their comparison is a
separate assertion; neither boundary is defined by transporting the other.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

local instance : (moduleUnderlyingSheaf X).Additive := ⟨by intros; rfl⟩

/-- The derived connecting morphism, computed from the injective horseshoe for `S`
and sections over `U`. It is independent of the additive-sheaf comparison. -/
def moduleCohomologyAtOpenBoundary [HasInjectiveResolutions X.Modules]
    (U : Opens X.carrier) {S : ShortComplex X.Modules} (hS : S.ShortExact) (p : ℕ) :
    (moduleCohomologyAtOpenFunctor X U p).obj S.X₃ ⟶
      (moduleCohomologyAtOpenFunctor X U (p + 1)).obj S.X₁ :=
  Functor.RightDerived.ResolutionConnecting.boundary hS
    (moduleSectionsEvaluationFunctor X U) p

/-- Forgetting module structure sends the specified short exact sequence to a
short exact sequence of additive sheaves. -/
theorem moduleUnderlyingShortExact {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (S.map (moduleUnderlyingSheaf X)).ShortExact := by
  letI : PreservesFiniteLimits (moduleUnderlyingSheaf X) :=
    (SheafOfModules.toSheaf_exact X.ringCatSheaf).1
  letI : PreservesFiniteColimits (moduleUnderlyingSheaf X) :=
    (SheafOfModules.toSheaf_exact X.ringCatSheaf).2
  exact hS.map_of_exact _

/-- The independent additive boundary is postcomposition with the Yoneda
extension class, in every degree, including degree zero. -/
def moduleCohomologyAtOpenExtBoundary
    [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
    [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]
    (U : Opens X.carrier) {S : ShortComplex X.Modules} (hS : S.ShortExact) (p : ℕ) :
    (Sheaf.cohomologyAtObjectFunctor (Opens.grothendieckTopology X.carrier) U p).obj
        ((moduleUnderlyingSheaf X).obj S.X₃) ⟶
      (Sheaf.cohomologyAtObjectFunctor (Opens.grothendieckTopology X.carrier) U (p + 1)).obj
        ((moduleUnderlyingSheaf X).obj S.X₁) :=
  AddCommGrpCat.ofHom ((moduleUnderlyingShortExact hS).extClass.postcomp _ rfl)

/-- On cohomology classes, the additive boundary is precisely Ext composition. -/
@[simp]
theorem moduleCohomologyAtOpenExtBoundary_apply
    [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
    [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]
    (U : Opens X.carrier) {S : ShortComplex X.Modules} (hS : S.ShortExact) (p : ℕ)
    (x : (Sheaf.cohomologyAtObjectFunctor (Opens.grothendieckTopology X.carrier) U p).obj
      ((moduleUnderlyingSheaf X).obj S.X₃)) :
    moduleCohomologyAtOpenExtBoundary U hS p x =
      x.comp (moduleUnderlyingShortExact hS).extClass rfl := rfl

/-- Naturality of the resolution connecting morphism in a morphism of short exact sequences. -/
@[reassoc]
theorem moduleCohomologyAtOpenBoundary_naturality [HasInjectiveResolutions X.Modules]
    (U : Opens X.carrier) {S T : ShortComplex X.Modules}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) (p : ℕ) :
    (moduleCohomologyAtOpenFunctor X U p).map φ.τ₃ ≫
        moduleCohomologyAtOpenBoundary U hT p =
      moduleCohomologyAtOpenBoundary U hS p ≫
        (moduleCohomologyAtOpenFunctor X U (p + 1)).map φ.τ₁ := sorry

/-- The three consecutive exactness statements around the connecting morphism. -/
theorem moduleCohomologyAtOpenBoundary_exact [HasInjectiveResolutions X.Modules]
    (U : Opens X.carrier) {S : ShortComplex X.Modules} (hS : S.ShortExact) (p : ℕ) :
    Function.Exact ((moduleCohomologyAtOpenFunctor X U p).map S.f)
        ((moduleCohomologyAtOpenFunctor X U p).map S.g) ∧
      Function.Exact ((moduleCohomologyAtOpenFunctor X U p).map S.g)
        (moduleCohomologyAtOpenBoundary U hS p) ∧
      Function.Exact (moduleCohomologyAtOpenBoundary U hS p)
        ((moduleCohomologyAtOpenFunctor X U (p + 1)).map S.f) := sorry

/-- The actual forward resolution comparison intertwines the independently
constructed derived and Ext boundaries. Only its forward components occur. -/
@[reassoc]
theorem moduleCohomologyAtOpenBoundary_compare
    [HasInjectiveResolutions X.Modules]
    [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
    [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]
    (U : Opens X.carrier) {S : ShortComplex X.Modules} (hS : S.ShortExact) (p : ℕ) :
    (forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u}).map
        (moduleCohomologyAtOpenBoundary U hS p) ≫
        (moduleCohomologyAtOpenForgetComparison U (p + 1)).app S.X₁ =
      (moduleCohomologyAtOpenForgetComparison U p).app S.X₃ ≫
        moduleCohomologyAtOpenExtBoundary U hS p := sorry

end AlgebraicGeometry.RingedSpace
