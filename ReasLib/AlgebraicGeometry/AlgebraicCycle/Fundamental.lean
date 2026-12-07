module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.LocallyFiniteSum

/-!
# Fundamental algebraic cycles

This file defines the fundamental cycle of a locally Noetherian scheme and its decomposition
into generic-point components.
-/

@[expose] public section

open Function Set Topology TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicCycle

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- The multiplicity of a generic point is the finite length of its local ring over itself. -/
noncomputable def genericMultiplicity (X : Scheme.{u}) [IsLocallyNoetherian X]
    (η : genericPoints X) : ℕ :=
  (Module.length (X.presheaf.stalk η.1) (X.presheaf.stalk η.1)).toNat

/-- The stalk at a component's generic point is a zero-dimensional Noetherian local
ring, so its length is finite even when the component is nonreduced. -/
theorem genericPoint_stalk_length_ne_top (X : Scheme.{u}) [IsLocallyNoetherian X]
    (η : genericPoints X) :
    Module.length (X.presheaf.stalk η.1) (X.presheaf.stalk η.1) ≠ ⊤ := by
  letI := specializationOrder X
  have hmax : IsMax η.1 := by
    intro z hηz
    change z ⤳ η.1 at hηz
    change η.1 ⤳ z
    apply specializes_iff_closure_subset.mpr
    exact η.2.2 isIrreducible_singleton.closure
      (specializes_iff_closure_subset.mp hηz)
  letI : Ring.KrullDimLE 0 (X.presheaf.stalk η.1) :=
    krullDimLE_of_coheight_le (Order.coheight_eq_zero.mpr hmax).le
  letI : IsArtinianRing (X.presheaf.stalk η.1) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  exact Module.length_ne_top

/-- The generic-point multiplicity recovers the length of the corresponding local ring. -/
theorem genericMultiplicity_eq_length (X : Scheme.{u}) [IsLocallyNoetherian X]
    (η : genericPoints X) :
    (genericMultiplicity X η : ℕ∞) =
      Module.length (X.presheaf.stalk η.1) (X.presheaf.stalk η.1) := by
  exact ENat.coe_toNat (genericPoint_stalk_length_ne_top X η)

/-- On an affine neighbourhood, the generic multiplicity is the length of the
localization at the actual prime corresponding to the component's generic point.
The comparison uses the canonical localization equivalence of the affine stalk. -/
theorem genericMultiplicity_eq_length_atPrime
    (X : Scheme.{u}) [IsLocallyNoetherian X] (η : genericPoints X)
    (U : X.Opens) (hU : IsAffineOpen U) (hη : η.1 ∈ U) :
    (genericMultiplicity X η : ℕ∞) =
      Module.length (Localization.AtPrime (hU.primeIdealOf ⟨η.1, hη⟩).asIdeal)
        (Localization.AtPrime (hU.primeIdealOf ⟨η.1, hη⟩).asIdeal) := by
  let p := hU.primeIdealOf ⟨η.1, hη⟩
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨η.1, hη⟩ : U)
  letI := hU.isLocalization_stalk ⟨η.1, hη⟩
  let e := IsLocalization.algEquiv p.asIdeal.primeCompl
    (Localization.AtPrime p.asIdeal) (X.presheaf.stalk η.1)
  rw [genericMultiplicity_eq_length]
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso e.toRingEquiv.idealComapOrderIso

/-- The same generic multiplicity in the localized-module convention used by the
minimal-prime length decomposition, with the coordinate ring as the module. -/
theorem genericMultiplicity_eq_length_localizedModule_atPrime
    (X : Scheme.{u}) [IsLocallyNoetherian X] (η : genericPoints X)
    (U : X.Opens) (hU : IsAffineOpen U) (hη : η.1 ∈ U) :
    (genericMultiplicity X η : ℕ∞) =
      Module.length (Localization.AtPrime (hU.primeIdealOf ⟨η.1, hη⟩).asIdeal)
        (LocalizedModule.AtPrime (hU.primeIdealOf ⟨η.1, hη⟩).asIdeal Γ(X, U)) := by
  rw [genericMultiplicity_eq_length_atPrime X η U hU hη]

/-- At an arbitrary point, localization of its local ring at a minimal prime has length
equal to the generic multiplicity of the corresponding global component. -/
theorem genericMultiplicity_eq_length_stalk_atPrime
    (X : Scheme.{u}) [IsLocallyNoetherian X] (x : X)
    (p : minimalPrimes (X.presheaf.stalk x)) :
    letI : p.1.IsPrime := p.2.isPrime
    (genericMultiplicity X
      (Scheme.PointClosure.stalkMinimalPrimesEquivGenerizations x p).1 : ℕ∞) =
      Module.length (Localization.AtPrime p.1) (Localization.AtPrime p.1) := by
  letI : p.1.IsPrime := p.2.isPrime
  rw [genericMultiplicity_eq_length]
  let e := (Scheme.PointClosure.stalkLocalizationIso x
    (⟨p.1, p.2.isPrime⟩ : PrimeSpectrum (X.presheaf.stalk x))).commRingCatIsoToRingEquiv
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso e.idealComapOrderIso

/-- The double-localization length in the localized-module convention used by the local
minimal-prime decomposition. -/
theorem genericMultiplicity_eq_length_stalk_localizedModule_atPrime
    (X : Scheme.{u}) [IsLocallyNoetherian X] (x : X)
    (p : minimalPrimes (X.presheaf.stalk x)) :
    letI : p.1.IsPrime := p.2.isPrime
    (genericMultiplicity X
      (Scheme.PointClosure.stalkMinimalPrimesEquivGenerizations x p).1 : ℕ∞) =
      Module.length (Localization.AtPrime p.1)
        (LocalizedModule.AtPrime p.1 (X.presheaf.stalk x)) := by
  letI : p.1.IsPrime := p.2.isPrime
  rw [genericMultiplicity_eq_length_stalk_atPrime X x p]

/-- The component-indexed form of the double-localization length formula, for exactly the
irreducible components passing through `x`. No global quasi-compactness is assumed. -/
theorem genericMultiplicity_component_eq_length_stalk_atPrime
    (X : Scheme.{u}) [IsLocallyNoetherian X] (x : X)
    (p : minimalPrimes (X.presheaf.stalk x)) :
    letI : p.1.IsPrime := p.2.isPrime
    (genericMultiplicity X (genericPoints.ofComponent
      (Scheme.PointClosure.stalkMinimalPrimesEquivComponents x p).1) : ℕ∞) =
      Module.length (Localization.AtPrime p.1)
        (LocalizedModule.AtPrime p.1 (X.presheaf.stalk x)) := by
  letI : p.1.IsPrime := p.2.isPrime
  rw [Scheme.PointClosure.stalkMinimalPrimesEquivComponents_genericPoint]
  exact genericMultiplicity_eq_length_stalk_localizedModule_atPrime X x p

/-- Starting with a component through `x`, the inverse correspondence supplies its minimal
stalk prime and identifies the local algebraic weight with its global generic multiplicity. -/
theorem genericMultiplicity_eq_length_stalk_of_component
    (X : Scheme.{u}) [IsLocallyNoetherian X] (x : X)
    (C : {C : irreducibleComponents X // x ∈ (C : Set X)}) :
    let p := (Scheme.PointClosure.stalkMinimalPrimesEquivComponents x).symm C
    letI : p.1.IsPrime := p.2.isPrime
    (genericMultiplicity X (genericPoints.ofComponent C.1) : ℕ∞) =
      Module.length (Localization.AtPrime p.1)
        (LocalizedModule.AtPrime p.1 (X.presheaf.stalk x)) := by
  let p := (Scheme.PointClosure.stalkMinimalPrimesEquivComponents x).symm C
  letI : p.1.IsPrime := p.2.isPrime
  simpa only [Equiv.apply_symm_apply] using
    genericMultiplicity_component_eq_length_stalk_atPrime X x
      ((Scheme.PointClosure.stalkMinimalPrimesEquivComponents x).symm C)

/-- The coefficient function defining the degree-`k` fundamental cycle has locally finite
support. -/
theorem fundamentalLocallyFiniteSupport (d : X → ℤ) (k : ℤ) :
    LocallyFiniteSupport (fun x ↦
      @dite ℤ (x ∈ genericPoints X ∧ d x = k) (Classical.propDecidable _)
        (fun hx ↦ (genericMultiplicity X ⟨x, hx.1⟩ : ℤ)) (fun _ ↦ 0)) := sorry

/-- The degree-`k` fundamental cycle of a locally Noetherian scheme with dimension function `d`. -/
noncomputable def fundamental (d : X → ℤ) (k : ℤ) : AlgebraicCycle X ℤ :=
  { toFun := fun x ↦
      @dite ℤ (x ∈ genericPoints X ∧ d x = k) (Classical.propDecidable _)
        (fun hx ↦ (genericMultiplicity X ⟨x, hx.1⟩ : ℤ)) (fun _ ↦ 0)
    supportWithinDomain' := Set.subset_univ _
    supportLocallyFiniteWithinDomain' := fun x _ ↦ fundamentalLocallyFiniteSupport d k x }

/-- At a generic point of degree `k`, the fundamental-cycle coefficient is its generic
multiplicity. -/
theorem fundamental_apply_generic (d : X → ℤ) (k : ℤ) (η : genericPoints X)
    (hη : d η.1 = k) :
    fundamental d k η.1 = (genericMultiplicity X η : ℤ) := sorry

/-- The fundamental cycle vanishes at points which are not generic points. -/
theorem fundamental_eq_zero_of_not_generic (d : X → ℤ) (k : ℤ) (x : X)
    (hx : x ∉ genericPoints X) :
    fundamental d k x = 0 := sorry

/-- The singleton component terms of a fundamental cycle form a locally finite family. -/
theorem fundamentalComponentsLocallyFinite (d : X → ℤ) (k : ℤ) :
    LocallyFinite fun η : genericPoints X ↦
      (if d η.1 = k then
        @Function.locallyFinsuppWithin.single X _ ℤ (Classical.decEq X) _
          η.1 (genericMultiplicity X η : ℤ)
      else 0).support := sorry

/-- A fundamental cycle is the locally finite sum of its generic-point components. -/
theorem fundamental_eq_sum_components (d : X → ℤ) (k : ℤ) :
    fundamental d k = locallyFiniteSum
      (fun η : genericPoints X ↦
        if d η.1 = k then
          @Function.locallyFinsuppWithin.single X _ ℤ (Classical.decEq X) _
            η.1 (genericMultiplicity X η : ℤ)
        else 0)
      (fundamentalComponentsLocallyFinite d k) := sorry

end AlgebraicGeometry.AlgebraicCycle
