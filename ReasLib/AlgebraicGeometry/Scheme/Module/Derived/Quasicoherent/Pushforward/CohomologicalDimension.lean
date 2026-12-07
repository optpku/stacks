module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Vanishing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologicalDimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PushforwardBounds
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage.DerivedComparison

/-!
# Cohomological dimension of derived pushforward

This module records upper cohomological bounds for derived pushforward of complexes with
quasicoherent cohomology, including a bound uniform under arbitrary base change.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.pushforwardCohomologyIn

/- The following two propositions transport the module-valued bounds along the canonical
  inclusion comparison. The base-change bound is fixed before choosing the new base. -/

/-- The truncation comparison transports a relative bound for ordinary pushforward to the
restricted ambient derived pushforward.  The ordinary/derived cohomology comparison is
available from the imported `HigherDirectImage.derivedCohomologyIso`. -/
theorem restrictedPushforward_upperBound_of_moduleBound {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace S]
    (N : ℕ)
    (hN : (RingedSpace.Hom.pushforward f.toShHom).HasCohomologicalDimensionLEOn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ((N : ℤ) - 1)) :
    ∃ n : ℤ, ∀ E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace),
      E.obj.IsLE 0 →
        ((pushforwardCohomologyIn f).obj E).obj.IsLE (n - 1) := by
  refine ⟨(N : ℤ), ?_⟩
  intro E hE
  haveI : ((RingedSpace.moduleDerivedPushforward f.toShHom).obj E.obj).IsLE
      ((N : ℤ) - 1) := by
    simpa only [zero_add] using modulePushforward_mapsLE f N hN E 0 hE
  let e : ((pushforwardCohomologyIn f).obj E).obj ≅
      (RingedSpace.moduleDerivedPushforward f.toShHom).obj E.obj :=
    (inclusionIso f).app E
  exact DerivedCategory.TStructure.t.isLE_of_iso e.symm _

/-- The same truncation comparison after arbitrary base change. -/
theorem restrictedPushforward_baseChange_upperBound_of_moduleBound
    {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace S]
    (hN : ∃ N : ℕ, ∀ ⦃S' : Scheme.{u}⦄ (g : S' ⟶ S),
      (RingedSpace.Hom.pushforward (pullback.snd f g).toShHom).HasCohomologicalDimensionLEOn
        (RingedSpace.quasiCoherentModuleProperty (pullback f g).toRingedSpace) ((N : ℤ) - 1)) :
    ∃ n : ℤ, ∀ ⦃S' : Scheme.{u}⦄ (g : S' ⟶ S)
      (E : DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty (pullback f g).toRingedSpace)),
      E.obj.IsLE 0 →
        ((pushforwardCohomologyIn (pullback.snd f g)).obj E).obj.IsLE (n - 1) := by
  obtain ⟨N, hN⟩ := hN
  refine ⟨(N : ℤ), ?_⟩
  intro S' g E hE
  haveI : ((RingedSpace.moduleDerivedPushforward (pullback.snd f g).toShHom).obj
      E.obj).IsLE ((N : ℤ) - 1) := by
    simpa only [zero_add] using
      modulePushforward_mapsLE (pullback.snd f g) N (hN g) E 0 hE
  let e : ((pushforwardCohomologyIn (pullback.snd f g)).obj E).obj ≅
      (RingedSpace.moduleDerivedPushforward (pullback.snd f g).toShHom).obj E.obj :=
    (inclusionIso (pullback.snd f g)).app E
  exact DerivedCategory.TStructure.t.isLE_of_iso e.symm _

/-- Over a quasi-compact base, derived pushforward along a quasi-compact and quasi-separated
morphism has a uniform upper cohomological bound on complexes whose positive cohomology
vanishes. -/
theorem uniformUpperBound {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace S] :
    ∃ N : ℤ, ∀ E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace),
      E.obj.IsLE 0 →
        ((pushforwardCohomologyIn f).obj E).obj.IsLE (N - 1) := by
  obtain ⟨N, hN⟩ := moduleDerivedPushforward_hasCohomologicalDimensionLEOn f
  exact restrictedPushforward_upperBound_of_moduleBound f N hN

/-- The upper cohomological bound for derived pushforward along a quasi-compact and
quasi-separated morphism can be chosen uniformly after every base change. -/
theorem baseChangeUpperBound {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace S] :
    ∃ N : ℤ, ∀ ⦃S' : Scheme.{u}⦄ (g : S' ⟶ S)
      (E : DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty (pullback f g).toRingedSpace)),
      E.obj.IsLE 0 →
        ((pushforwardCohomologyIn (pullback.snd f g)).obj E).obj.IsLE (N - 1) := by
  exact restrictedPushforward_baseChange_upperBound_of_moduleBound f
    (moduleDerivedPushforward_hasCohomologicalDimensionLEOn_after_baseChange f)

end AlgebraicGeometry.Scheme.DerivedQCoh.pushforwardCohomologyIn

end
