module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Hom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Fixed rank of the first direct image for a represented morphism

The étale module in this statement is the native `higherDirectImageOne` used by
the stable-curve locus, rather than a new choice of a higher direct image.
The comparison is a property of those two existing models. It supplies no
chosen isomorphism or inverse from its proof.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry SheafOfModules
open AlgebraicGeometry.RingedSpace.Hom

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

section SchemeEtaleComparison

-- Match the native derived-functor instances of the chart-comparison owner.
attribute [local instance 2000] Abelian.toPreadditive
attribute [local instance] SchemeEtaleModules.nativeSchemeResolutions

/-! The first bridge is stated separately from the derived comparison.  It is
the fixed-rank assertion for the native algebraic-space module and its
canonical `toScheme` chart; keeping it propositional prevents an admitted
comparison from becoming data. -/

theorem higherDirectImageOne_ofOverMap_native_toScheme_rank_iff
    {S : Scheme.{u}} {U V : Over S} (h : U ⟶ V) (g : ℕ) :
    IsFiniteLocallyFreeOfRank g
        (AlgebraicSpace.higherDirectImageOne (ofOverMap h)) ↔
      IsFiniteLocallyFreeOfRank g
        ((SchemeEtaleModules.toScheme V).obj
          (AlgebraicSpace.higherDirectImageOne (ofOverMap h))) := by
  exact SchemeEtaleModules.toScheme_fixedRank_iff V _ g

/-- In native scheme-chart coordinates, fixed rank of the algebraic-space `R¹`
agrees with fixed rank of the scheme small étale `R¹` of the structure module.
Both modules retain their original coefficient and section universes. This
chart comparison requires no quasi-compactness or quasi-separatedness. -/
theorem higherDirectImageOne_ofOverMap_schemeEtale_rank_iff
    {S : Scheme.{u}} {U V : Over S} (h : U ⟶ V) (g : ℕ) :
    IsFiniteLocallyFreeOfRank g
        ((SchemeEtaleModules.toScheme V).obj
          (AlgebraicSpace.higherDirectImageOne (ofOverMap h))) ↔
      IsFiniteLocallyFreeOfRank g
        ((((Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}).rightDerived 1).obj
          (unit (Scheme.Etale.Small.structureSheaf U.left))) := by
  exact IsFiniteLocallyFreeOfRank.iff_of_iso
    (SchemeEtaleModules.nativeHigherDirectImageOneSchemeIso h) g

end SchemeEtaleComparison

/-- In scheme-chart coordinates, fixed rank of the native `R¹` agrees with
fixed rank of the small étale associated module of the Zariski `R¹`.
Full faithfulness descends the carrier-lifted 071N comparison before applying
the fixed-rank predicate, so coefficients and carriers remain in universe `u`. -/
theorem higherDirectImageOne_ofOverMap_associated_rank_iff
    {S : Scheme.{u}} {U V : Over S} (h : U ⟶ V)
    [AlgebraicGeometry.QuasiCompact h.left] [AlgebraicGeometry.QuasiSeparated h.left] (g : ℕ) :
    IsFiniteLocallyFreeOfRank g
        ((SchemeEtaleModules.toScheme V).obj
          (AlgebraicSpace.higherDirectImageOne (ofOverMap h))) ↔
      IsFiniteLocallyFreeOfRank g
        (Scheme.AssociatedModule.small .etale V.left
          (higherDirectImageModule h.left.toShHom (unit U.left.ringCatSheaf) 1)) := by
  let ff : (Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left).FullyFaithful := by
    change (SheafOfModules.UniverseLift.FixedCoefficients.functor.{u, u, u + 1}
      (Scheme.Etale.Small.structureSheaf V.left)).FullyFaithful
    exact SheafOfModules.UniverseLift.FixedCoefficients.fullyFaithfulFunctor _
  obtain ⟨e⟩ :=
    SchemeEtaleModules.nativeCarrierHigherDirectImageOneAssociatedTerminal_isomorphic h
  exact IsFiniteLocallyFreeOfRank.iff_of_iso
    (ff.preimageIso (e ≪≫
      (Scheme.Etale.Small.ModuleUniverseComparison.associatedCarrierIso V.left _).symm)) g

/-- For a quasi-compact and quasi-separated morphism of schemes, the native small étale `R¹ f_* 𝒪`
has finite local rank `g` exactly when the Zariski `R¹ f_* 𝒪` does.
No nonemptiness, field, flatness or Noetherian hypothesis is required.
The underlying comparison uses restriction of quasi-coherent higher direct
images and descent of finite locally free modules from the étale topology.

This named proposition is the remaining scheme/space rank-comparison proof
obligation; it must not be used to choose module isomorphism data. -/
theorem higherDirectImageOne_ofOverMap_rank_iff
    {S : Scheme.{u}} {U V : Over S} (h : U ⟶ V)
    [AlgebraicGeometry.QuasiCompact h.left] [AlgebraicGeometry.QuasiSeparated h.left] (g : ℕ) :
    IsFiniteLocallyFreeOfRank g (AlgebraicSpace.higherDirectImageOne (ofOverMap h)) ↔
      IsFiniteLocallyFreeOfRank g
        (higherDirectImageModule h.left.toShHom (unit U.left.ringCatSheaf) 1) := by
  exact (higherDirectImageOne_ofOverMap_native_toScheme_rank_iff h g).trans
    ((higherDirectImageOne_ofOverMap_associated_rank_iff h g).trans
      (Scheme.AssociatedModule.associated_rank_iff h.left
        (unit U.left.ringCatSheaf) 1 g))

end AlgebraicGeometry.AlgebraicSpace.Modules
