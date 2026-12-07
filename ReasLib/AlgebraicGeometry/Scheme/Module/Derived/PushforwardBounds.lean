module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Vanishing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologicalDimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage.DerivedComparison

/-!
# Cohomological bounds for ordinary module pushforward

This module owns the bounds for ordinary module pushforward.  The source and target are written in
the ringed-space module presentation, where `higherDirectImageModuleFunctor` is the ordinary
right-derived functor of sheaf pushforward.  Its comparison with total derived pushforward is the
canonical `Functor.RightDerived.Homotopy.singleHomologyIso` (and the exported
`HigherDirectImage.derivedCohomologyIso` components).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.pushforwardCohomologyIn

/-- The ordinary higher-direct-image functor in the scheme-module presentation.  This is an
identity-on-data transport of `higherDirectImageModuleFunctor` across the canonical ambient
module equivalences; the bound below is stated in the ringed-space presentation so that it can
be consumed directly by the derived pushforward APIs. -/
noncomputable def schemeHigherDirectImageModuleFunctor
    {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ) : X.Modules ⥤ S.Modules :=
  (Scheme.Modules.ringedSpaceEquivalence X).functor ⋙
    RingedSpace.Hom.higherDirectImageModuleFunctor f.toShHom n ⋙
      (Scheme.Modules.ringedSpaceEquivalence S).inverse

/-- Ordinary higher direct image and total derived pushforward agree after changing the module
presentation.  The middle isomorphism is the existing canonical single-complex comparison, so
this declaration introduces no independently chosen derived object or inverse. -/
noncomputable def schemeHigherDirectImageDerivedCohomologyIso
    {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules) (n : ℕ) :
    (schemeHigherDirectImageModuleFunctor f n).obj M ≅
      (Scheme.Modules.ringedSpaceEquivalence S).inverse.obj
        ((DerivedCategory.homologyFunctor S.toRingedSpace.Modules (n : ℤ)).obj
          ((RingedSpace.moduleDerivedPushforward f.toShHom).obj
            ((DerivedCategory.singleFunctor X.toRingedSpace.Modules 0).obj
              ((Scheme.Modules.ringedSpaceEquivalence X).functor.obj M)))) := by
  exact (Scheme.Modules.ringedSpaceEquivalence S).inverse.mapIso
    (AlgebraicGeometry.RingedSpace.Hom.HigherDirectImage.derivedCohomologyIso
      f.toShHom ((Scheme.Modules.ringedSpaceEquivalence X).functor.obj M) n)

/-- Uniform relative cohomological dimension of ordinary module pushforward on quasicoherent
modules.  The bound is obtained from the higher-direct-image vanishing theorem. -/
theorem moduleDerivedPushforward_hasCohomologicalDimensionLEOn {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace S] :
    ∃ N : ℕ,
      (RingedSpace.Hom.pushforward f.toShHom).HasCohomologicalDimensionLEOn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ((N : ℤ) - 1) := by
  obtain ⟨N, hN⟩ := Scheme.eventually_higherDirectImageModule_isZero_of_quasiCompact_base f
  refine ⟨N, ?_⟩
  intro p hp M hM
  exact hN M hM p (by omega)

/-- The preceding relative bound is uniform for every pullback of the morphism. -/
theorem moduleDerivedPushforward_hasCohomologicalDimensionLEOn_after_baseChange
    {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace S] :
    ∃ N : ℕ, ∀ ⦃S' : Scheme.{u}⦄ (g : S' ⟶ S),
      (RingedSpace.Hom.pushforward (pullback.snd f g).toShHom).HasCohomologicalDimensionLEOn
        (RingedSpace.quasiCoherentModuleProperty (pullback f g).toRingedSpace) ((N : ℤ) - 1) := by
  obtain ⟨N, hN⟩ := Scheme.HigherDirectImage.eventually_isZero_after_baseChange f
  refine ⟨N, ?_⟩
  intro S' g p hp M hM
  exact hN g M hM p (by omega)

end AlgebraicGeometry.Scheme.DerivedQCoh.pushforwardCohomologyIn

end
