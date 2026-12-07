module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.CohomologyBaseChange.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Single
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.BaseChange

/-!
# Perfect derived pushforward under flatness hypotheses

Derived pushforward along a flat proper finitely presented morphism preserves
perfect complexes and commutes with arbitrary cartesian base change. Without
flatness of the morphism, the same conclusions hold for finitely presented
modules flat over the target, viewed as complexes concentrated in degree zero.
For these modules the base-change target uses ordinary pullback, as in Stacks,
Tag 0A1K, rather than derived pullback of the module.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Limits
open CategoryTheory.DerivedCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- Derived pushforward of a perfect complex along a flat proper finitely
presented morphism of algebraic spaces is perfect. -/
theorem pushforwardDerived_isPerfect_of_proper_flat
    (f : X ⟶ Y) [Proper f] [FinitePresentation f] [Flat f]
    (E : ModuleDerived X) (hE : IsPerfect E) :
    IsPerfect ((Modules.moduleDerivedPushforward f).obj E) := sorry

/-- The canonical derived base-change map for a perfect complex along a flat
proper finitely presented morphism of algebraic spaces is an isomorphism for
every cartesian base change. -/
theorem pushforwardDerived_baseChange_isIso_of_proper_flat
    {X' Y' : AlgebraicSpace S} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    [Proper f] [Flat f] [FinitePresentation f]
    (sq : IsPullback g' f' f g) (E : ModuleDerived X) (hE : IsPerfect E) :
    IsIso ((DerivedBaseChange.map (derivedPullbackPushforwardAdjunction f)
        (derivedPullbackPushforwardAdjunction f')
        (DerivedQCoh.cohomologyBaseChangeCartesianIso sq)).app E) := sorry

/-- Derived pushforward of a finitely presented module flat over the target of a
proper finitely presented morphism of algebraic spaces is perfect when the module
is viewed as a complex concentrated in degree zero. -/
theorem pushforwardDerived_single_isPerfect_of_proper
    (f : X ⟶ Y) [Proper f] [FinitePresentation f]
    (G : Modules X) (hG_fp : G.IsFinitePresentation)
    (hG_flat : ∀ x, Modules.flatOverAt G f x) :
    IsPerfect ((Modules.moduleDerivedPushforward f).obj
      ((DerivedCategory.singleFunctor (Modules X) 0).obj G)) := sorry

/-- The derived base-change mate followed by pushforward of the canonical comparison
from derived to ordinary pullback of a finitely presented module flat over the
target is an isomorphism for every cartesian base change along a proper finitely
presented morphism. The ordinary pullback is placed in degree zero (Stacks,
Tags 0CTM and 0A1K); relative flatness does not make its derived pullback agree
with ordinary pullback. -/
theorem pushforwardDerived_single_baseChange_isIso_of_proper
    {X' Y' : AlgebraicSpace S} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    [Proper f] [FinitePresentation f]
    (sq : IsPullback g' f' f g) (G : Modules X) (hG_fp : G.IsFinitePresentation)
    (hG_flat : ∀ x, Modules.flatOverAt G f x) :
    IsIso (((DerivedBaseChange.map (derivedPullbackPushforwardAdjunction f)
        (derivedPullbackPushforwardAdjunction f')
        (DerivedQCoh.cohomologyBaseChangeCartesianIso sq)).app
      ((DerivedCategory.singleFunctor (Modules X) 0).obj G)) ≫
        (Modules.moduleDerivedPushforward f').map (singlePullbackComparison g' G 0)) := sorry

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
