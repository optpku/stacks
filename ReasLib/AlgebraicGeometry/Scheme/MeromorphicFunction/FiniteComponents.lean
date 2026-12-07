module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.MeromorphicFunction
public import ReasLib.Algebra.Category.Ring.Sheaf.Localization
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Coproduct.Affine
public import ReasLib.RingTheory.Localization.TotalQuotient.MinimalPrimeLocalizations
public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Affine
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic
public import ReasLib.AlgebraicGeometry.Scheme.RationalFunction
public import ReasLib.AlgebraicGeometry.Scheme.WeaklyAssociatedPoints
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak.ZeroDivisor
public import ReasLib.Topology.Presheaf.Localization
public import ReasLib.AlgebraicGeometry.Scheme.MeromorphicFunction.AffineBasis
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.KrullDimension.Zero
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Dimension

/-!
# Meromorphic functions on schemes with locally finite components

The meromorphic-function sheaf of a scheme whose quasi-compact opens have finitely many
irreducible components can be described using the stalks at the generic points of those
components. This file also records the resulting quasi-coherence and total-quotient properties.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-- The canonical morphism from the spectrum of the local ring at a generic point to the
scheme. -/
abbrev genericPointStalkMap (η : genericPoints X) :
    Spec (CommRingCat.of (X.presheaf.stalk η.1)) ⟶ X :=
  X.fromSpecStalk η.1

/-- The direct image on `X` of the structure sheaf of the spectrum of the local ring at a
generic point. -/
abbrev genericPointStalkPushforwardSheaf (η : genericPoints X) :
    TopCat.Sheaf CommRingCat X.toTopCat :=
  (TopCat.Sheaf.pushforward CommRingCat (genericPointStalkMap X η).base).obj
    (Spec (CommRingCat.of (X.presheaf.stalk η.1))).sheaf

/-- The product of the direct images of the generic-point local-ring structure sheaves. -/
abbrev genericPointStalkPushforwardProductSheaf :
    TopCat.Sheaf CommRingCat X.toTopCat :=
  ∏ᶜ fun η : genericPoints X ↦ genericPointStalkPushforwardSheaf X η

section AffinePresheafSections

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Weak association on the scheme implies minimality on every affine section ring. -/
theorem affine_weaklyAssociatedPrimes_subset_minimalPrimes
    (hweak : X.weakAss ⊆ genericPoints X) (U : X.Opens) (hU : IsAffineOpen U) :
    weaklyAssociatedPrimes Γ(X, U) Γ(X, U) ⊆ minimalPrimes Γ(X, U) := by
  letI : (SheafOfModules.unit X.ringCatSheaf : X.Modules).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (Limits.coproductUniqueIso
        (fun _ : PUnit ↦ SheafOfModules.unit X.ringCatSheaf))
      (inferInstanceAs
        ((SheafOfModules.free (R := X.ringCatSheaf) PUnit).IsQuasicoherent))
  intro q hq
  let p : PrimeSpectrum Γ(X, U) := ⟨q, (Classical.choose_spec hq).1.1⟩
  have hpweak : hU.fromSpec p ∈ X.weakAss :=
    (Scheme.Modules.mem_weaklyAssociatedPrimes_sections_iff_fromSpec_mem_weakAss
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) hU p).mp hq
  have hpgeneric : hU.fromSpec p ∈ genericPoints X := hweak hpweak
  have hopen : Topology.IsOpenEmbedding (hU.fromSpec : Spec Γ(X, U) ⟶ X) :=
    (inferInstance : IsOpenImmersion hU.fromSpec).base_open
  have hmeet :
      (closure ({hU.fromSpec p} : Set X) ∩ Set.range hU.fromSpec).Nonempty :=
    ⟨hU.fromSpec p, subset_closure (Set.mem_singleton _), p, rfl⟩
  have hcomponent :
      hU.fromSpec ⁻¹' closure ({hU.fromSpec p} : Set X) ∈
        irreducibleComponents (Spec Γ(X, U)) :=
    preimage_mem_irreducibleComponents hpgeneric hopen hmeet
  have hclosure :
      closure ({p} : Set (Spec Γ(X, U))) =
        hU.fromSpec ⁻¹' closure ({hU.fromSpec p} : Set X) := by
    rw [hopen.isOpenMap.preimage_closure_eq_closure_preimage hopen.continuous]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact hopen.injective.eq_iff.symm
  have hpminimal : p.asIdeal ∈ minimalPrimes Γ(X, U) := by
    rw [← PrimeSpectrum.vanishingIdeal_singleton]
    exact PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr
      (by exact hclosure.symm ▸ hcomponent)
  exact hpminimal

/-- Under the scheme weak-association hypothesis, zero divisors are precisely the union
of the minimal primes; this is a consequence, not an additional input. -/
theorem affine_zeroDivisors_eq_iUnion_minimalPrimes
    (hweak : X.weakAss ⊆ genericPoints X) (U : X.Opens) (hU : IsAffineOpen U) :
    (⋃ q : minimalPrimes Γ(X, U), (q.1 : Set Γ(X, U))) =
      {s : Γ(X, U) | s ∉ nonZeroDivisors Γ(X, U)} := by
  classical
  ext s
  constructor
  · intro hs hreg
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hs
    exact Set.disjoint_left.mp
      (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes q.2) hq hreg
  · intro hs
    have hex : ∃ m : Γ(X, U), m ≠ 0 ∧ s • m = 0 := by
      change s ∉ nonZeroDivisors Γ(X, U) at hs
      rw [mem_nonZeroDivisors_iff_right] at hs
      push Not at hs
      obtain ⟨m, hm, hmn⟩ := hs
      exact ⟨m, hmn, by simpa only [smul_eq_mul, mul_comm] using hm⟩
    have hmem : s ∈ ⋃ q ∈ weaklyAssociatedPrimes Γ(X, U) Γ(X, U), (q : Set Γ(X, U)) := by
      rw [weaklyAssociatedPrimes.biUnion_eq_zero_divisors]
      exact hex
    obtain ⟨q, hq, hsq⟩ := Set.mem_iUnion₂.mp hmem
    exact Set.mem_iUnion.mpr
      ⟨⟨q, affine_weaklyAssociatedPrimes_subset_minimalPrimes X hweak U hU hq⟩, hsq⟩

namespace GenericPointCoproduct.Affine

/-- The generic point of a minimal prime lies in its affine chart. -/
theorem genericPointOfMinimalPrime_mem (U : X.affineOpens)
    (q : minimalPrimes Γ(X, (U : X.Opens))) :
    (genericPointOfMinimalPrime U q).1 ∈ (U : X.Opens) :=
  (U.2.isoSpec.inv ⟨q.1, q.2.isPrime⟩).2

/-- The prime corresponding to a generic point in an affine open is minimal. -/
theorem primeIdealOf_genericPoint_mem_minimalPrimes (U : X.affineOpens)
    (η : genericPoints X) (hη : η.1 ∈ (U : X.Opens)) :
    (U.2.primeIdealOf ⟨η.1, hη⟩).asIdeal ∈ minimalPrimes Γ(X, (U : X.Opens)) := by
  let p := U.2.primeIdealOf ⟨η.1, hη⟩
  have hp : U.2.fromSpec p = η.1 := U.2.fromSpec_primeIdealOf ⟨η.1, hη⟩
  have hopen : Topology.IsOpenEmbedding
      (U.2.fromSpec : Spec Γ(X, (U : X.Opens)) ⟶ X) :=
    (inferInstance : IsOpenImmersion U.2.fromSpec).base_open
  have hpre := preimage_mem_irreducibleComponents η.2 hopen
    ⟨η.1, subset_closure (Set.mem_singleton _), p, hp⟩
  have hclosure : closure ({p} : Set (Spec Γ(X, (U : X.Opens)))) =
      U.2.fromSpec ⁻¹' closure ({η.1} : Set X) := by
    rw [hopen.isOpenMap.preimage_closure_eq_closure_preimage hopen.continuous]
    congr 1
    ext z
    change z = p ↔ U.2.fromSpec z = η.1
    rw [← hp]
    exact hopen.injective.eq_iff.symm
  rw [← PrimeSpectrum.vanishingIdeal_singleton p]
  exact PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr (hclosure.symm ▸ hpre)

/-- The affine correspondence, with explicit inverse given by `primeIdealOf`.
It includes exactly the generic points contained in the open. -/
def affineMinimalPrimesEquivGenericPoints (U : X.affineOpens) :
    minimalPrimes Γ(X, (U : X.Opens)) ≃
      {η : genericPoints X // η.1 ∈ (U : X.Opens)} where
  toFun q := ⟨genericPointOfMinimalPrime U q, genericPointOfMinimalPrime_mem X U q⟩
  invFun η := ⟨(U.2.primeIdealOf ⟨η.1.1, η.2⟩).asIdeal,
    primeIdealOf_genericPoint_mem_minimalPrimes X U η.1 η.2⟩
  left_inv q := by
    apply Subtype.ext
    change (U.2.primeIdealOf
      ⟨(genericPointOfMinimalPrime U q).1, genericPointOfMinimalPrime_mem X U q⟩).asIdeal =
        (⟨q.1, q.2.isPrime⟩ : PrimeSpectrum Γ(X, (U : X.Opens))).asIdeal
    apply congrArg PrimeSpectrum.asIdeal
    apply (inferInstance : IsOpenImmersion U.2.fromSpec).base_open.injective
    exact U.2.fromSpec_primeIdealOf _
  right_inv η := by
    apply Subtype.ext
    apply Subtype.ext
    exact U.2.fromSpec_primeIdealOf _


/-- The canonical map from an affine section ring to the product of the stalks at the
minimal-prime generic points lying over that affine.  The point and its membership in the
affine open are both determined by the affine chart; no choice of representatives is used. -/
noncomputable def affineGenericPointStalkProductMap
    (U : X.affineOpens) :
    Γ(X, (U : X.Opens)) →+*
      (∀ q : minimalPrimes Γ(X, (U : X.Opens)),
        X.presheaf.stalk (genericPointOfMinimalPrime U q).1) := by
  classical
  let hmem (q : minimalPrimes Γ(X, (U : X.Opens))) :
      (genericPointOfMinimalPrime U q).1 ∈ (U : X.Opens) := by
    change U.2.fromSpec ⟨q.1, q.2.isPrime⟩ ∈ (U : X.Opens)
    exact (congrArg (fun V : Set X ↦
      U.2.fromSpec ⟨q.1, q.2.isPrime⟩ ∈ V) U.2.range_fromSpec).mp ⟨_, rfl⟩
  exact RingHom.pi fun q ↦ X.presheaf.germ (U : X.Opens)
    (genericPointOfMinimalPrime U q).1 (hmem q)
    |>.hom

/-- The section-ring algebra on a generic-point stalk over an affine chart. -/
noncomputable abbrev affineGenericPointStalkAlgebra
    (U : X.affineOpens) (q : minimalPrimes Γ(X, (U : X.Opens))) :
    Algebra Γ(X, (U : X.Opens))
      (X.presheaf.stalk (genericPointOfMinimalPrime U q).1) := by
  classical
  let hmem : (genericPointOfMinimalPrime U q).1 ∈ (U : X.Opens) := by
    change U.2.fromSpec ⟨q.1, q.2.isPrime⟩ ∈ (U : X.Opens)
    exact (congrArg (fun V : Set X ↦
      U.2.fromSpec ⟨q.1, q.2.isPrime⟩ ∈ V) U.2.range_fromSpec).mp ⟨_, rfl⟩
  exact TopCat.Presheaf.algebra_section_stalk X.presheaf
    ⟨(genericPointOfMinimalPrime U q).1, hmem⟩

attribute [instance] affineGenericPointStalkAlgebra

/-- At each generic point over an affine chart, the stalk is canonically the localization at the
corresponding minimal prime. -/
noncomputable def affineMinimalPrimeLocalizationToStalk
    (U : X.affineOpens) (q : minimalPrimes Γ(X, (U : X.Opens))) :
    Localization.AtPrime q.1 ≃ₐ[Γ(X, (U : X.Opens))]
      X.presheaf.stalk (genericPointOfMinimalPrime U q).1 := by
  let p : PrimeSpectrum Γ(X, (U : X.Opens)) := ⟨q.1, q.2.isPrime⟩
  let x : X := (genericPointOfMinimalPrime U q).1
  have hx : x ∈ (U : X.Opens) := by
    change U.2.fromSpec p ∈ (U : X.Opens)
    exact (congrArg (fun V : Set X ↦ U.2.fromSpec p ∈ V)
      U.2.range_fromSpec).mp ⟨p, rfl⟩
  letI : Algebra Γ(X, (U : X.Opens)) (X.presheaf.stalk x) :=
    affineGenericPointStalkAlgebra X U q
  have hxpoint : U.2.fromSpec (U.2.primeIdealOf ⟨x, hx⟩) = x := by
    rw [U.2.fromSpec_primeIdealOf]
  have hp' : U.2.primeIdealOf ⟨x, hx⟩ = p := by
    apply (inferInstance : IsOpenImmersion U.2.fromSpec).base_open.injective
    simpa [x, GenericPointCoproduct.Affine.genericPointOfMinimalPrime] using hxpoint
  have hp : (U.2.primeIdealOf ⟨x, hx⟩).asIdeal = q.1 := by
    rw [hp']
  letI : IsLocalization.AtPrime (X.presheaf.stalk x) q.1 :=
    by
      simpa [hp, affineGenericPointStalkAlgebra] using U.2.isLocalization_stalk ⟨x, hx⟩
  change Localization.AtPrime q.1 ≃ₐ[Γ(X, (U : X.Opens))]
    X.presheaf.stalk x
  exact IsLocalization.algEquiv q.1.primeCompl
    (Localization.AtPrime q.1) (X.presheaf.stalk x)

/-- The product of the affine minimal-prime localizations identifies canonically with the
product of the corresponding generic-point stalks. -/
noncomputable def affineMinimalPrimeLocalizationProductToStalkProduct
    (U : X.affineOpens) :
    (∀ q : minimalPrimes Γ(X, (U : X.Opens)), Localization.AtPrime q.1) ≃ₐ[
      Γ(X, (U : X.Opens))]
      (∀ q : minimalPrimes Γ(X, (U : X.Opens)),
        X.presheaf.stalk (genericPointOfMinimalPrime U q).1) := by
  classical
  exact AlgEquiv.piCongrRight (fun q ↦ affineMinimalPrimeLocalizationToStalk X U q)

/-- The non-reduced minimal-prime product calculation is the affine stalk-product comparison used
by the meromorphic localization.  Its proof is the transport of
`fractionRing_isLocalization_pi_minimalPrimeLocalizations` across the canonical product
equivalence above. The transported algebra map is the germ map, as recorded by the
preceding computation rule. -/
theorem affineGenericPointStalkProductMap_eq_algebraMap
    (U : X.affineOpens) :
    affineGenericPointStalkProductMap X U =
      algebraMap Γ(X, (U : X.Opens))
        (∀ q : minimalPrimes Γ(X, (U : X.Opens)),
          X.presheaf.stalk (genericPointOfMinimalPrime U q).1) := by
  rfl

theorem affineGenericPointStalkProductMap_isLocalization
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) (U : X.affineOpens) :
    IsLocalization (nonZeroDivisors Γ(X, (U : X.Opens)))
      (∀ q : minimalPrimes Γ(X, (U : X.Opens)),
        X.presheaf.stalk (genericPointOfMinimalPrime U q).1) ∧
      affineGenericPointStalkProductMap X U =
        algebraMap Γ(X, (U : X.Opens))
          (∀ q : minimalPrimes Γ(X, (U : X.Opens)),
            X.presheaf.stalk (genericPointOfMinimalPrime U q).1) := by
  letI : Finite (minimalPrimes Γ(X, (U : X.Opens))) :=
    Scheme.affineOpen_sections_finite_minimalPrimes U
  letI : IsLocalization (nonZeroDivisors Γ(X, (U : X.Opens)))
      (∀ q : minimalPrimes Γ(X, (U : X.Opens)), Localization.AtPrime q.1) :=
    Localization.MinimalPrimeLocalizations.fractionRing_isLocalization_pi_minimalPrimeLocalizations
      Γ(X, (U : X.Opens))
      (affine_zeroDivisors_eq_iUnion_minimalPrimes X hweak U.1 U.2)
  refine ⟨?_, affineGenericPointStalkProductMap_eq_algebraMap X U⟩
  exact IsLocalization.isLocalization_of_algEquiv
    (nonZeroDivisors Γ(X, (U : X.Opens)))
    (affineMinimalPrimeLocalizationProductToStalkProduct X U)

end GenericPointCoproduct.Affine

/-- Componentwise restriction of regular functions along the canonical generic-point maps.
This map uses the structure maps of those scheme morphisms, without choosing isomorphisms. -/
def toGenericPointStalkPushforwardProductSheaf :
    X.sheaf ⟶ genericPointStalkPushforwardProductSheaf X :=
  Limits.Pi.lift (f := fun η : genericPoints X ↦ genericPointStalkPushforwardSheaf X η)
    (fun (η : genericPoints X) ↦
    (⟨(genericPointStalkMap X η).c⟩ :
      X.sheaf ⟶ genericPointStalkPushforwardSheaf X η))

/-- The spectrum of a generic-point local ring maps constantly to that generic point. -/
theorem genericPointStalkMap_apply (η : genericPoints X)
    (y : Spec (X.presheaf.stalk η.1)) :
    genericPointStalkMap X η y = η.1 := by
  have hspec : genericPointStalkMap X η y ⤳ η.1 :=
    Scheme.range_fromSpecStalk.subset ⟨y, rfl⟩
  have hback : η.1 ⤳ genericPointStalkMap X η y := by
    rw [specializes_iff_mem_closure]
    exact η.2.2 isIrreducible_singleton.closure
      (specializes_iff_closure_subset.mp hspec) (subset_closure (Set.mem_singleton _))
  exact (hspec.antisymm hback).eq

/-- Generic-point stalks have dimension zero, directly from the injective map of spectra
and the maximality of the generic point's irreducible closure. -/
theorem genericPointStalk_ringKrullDimLE_zero (η : genericPoints X) :
    Ring.KrullDimLE 0 (X.presheaf.stalk η.1) := by
  apply Ring.krullDimLE_zero_iff.mpr
  intro I hI
  let y : Spec (X.presheaf.stalk η.1) := ⟨I, hI⟩
  have hy : y = IsLocalRing.closedPoint (X.presheaf.stalk η.1) := by
    apply (X.fromSpecStalk η.1).isEmbedding.injective
    exact (genericPointStalkMap_apply X η y).trans Scheme.fromSpecStalk_closedPoint.symm
  have hIeq : I = IsLocalRing.maximalIdeal (X.presheaf.stalk η.1) :=
    congrArg PrimeSpectrum.asIdeal hy
  rw [hIeq]
  infer_instance

/-- A generic-point spectrum lies wholly over any open containing the generic point. -/
theorem genericPointStalkMap_preimage_eq_top (η : genericPoints X) (U : X.Opens)
    (hη : η.1 ∈ U) : genericPointStalkMap X η ⁻¹ᵁ U = ⊤ := by
  ext y
  change genericPointStalkMap X η y ∈ U ↔ True
  rw [genericPointStalkMap_apply]
  exact iff_true_intro hη

/-- Evaluation of one pushforward factor on an open containing its generic point. -/
def genericPointStalkPushforwardSectionIso (η : genericPoints X) (U : X.Opens)
    (hη : η.1 ∈ U) :
    (genericPointStalkPushforwardSheaf X η).obj.obj (op U) ≅
      X.presheaf.stalk η.1 :=
  (Spec (X.presheaf.stalk η.1)).presheaf.mapIso
      (eqToIso (genericPointStalkMap_preimage_eq_top X η U hη)).op.symm ≪≫
    Scheme.ΓSpecIso _

/-- Outside the generic point a pushforward factor has a unique section. -/
theorem genericPointStalkPushforwardSection_subsingleton (η : genericPoints X)
    (U : X.Opens) (hη : η.1 ∉ U) :
    Subsingleton ((genericPointStalkPushforwardSheaf X η).obj.obj (op U)) := by
  constructor
  intro s t
  apply TopCat.Presheaf.section_ext
    (Spec (X.presheaf.stalk η.1)).sheaf _ s t
  intro y hy
  change genericPointStalkMap X η y ∈ U at hy
  rw [genericPointStalkMap_apply] at hy
  exact (hη hy).elim

/-- Products of sheaves are evaluated objectwise. This identifies actual sections,
using only the limit universal property. -/
def genericPointStalkPushforwardProductSectionsIso (U : X.Opens) :
    (genericPointStalkPushforwardProductSheaf X).obj.obj (op U) ≅
      CommRingCat.of (∀ η : genericPoints X,
        (genericPointStalkPushforwardSheaf X η).obj.obj (op U)) :=
  (Limits.isLimitOfHasProductOfPreservesLimit
    (sheafToPresheaf (Opens.grothendieckTopology X.toTopCat) CommRingCat ⋙
      (CategoryTheory.evaluation (Opens X.toTopCat)ᵒᵖ CommRingCat).obj (op U))
    (fun η : genericPoints X ↦ genericPointStalkPushforwardSheaf X η)).conePointUniqueUpToIso
      (CommRingCat.piFanIsLimit _)

@[simp]
theorem genericPointStalkPushforwardProductSectionsIso_apply (U : X.Opens)
    (s : (genericPointStalkPushforwardProductSheaf X).obj.obj (op U))
    (η : genericPoints X) :
    (genericPointStalkPushforwardProductSectionsIso X U).hom s η =
      (Limits.Pi.π (fun η ↦ genericPointStalkPushforwardSheaf X η) η).hom.app (op U) s := by
  let E := sheafToPresheaf (Opens.grothendieckTopology X.toTopCat) CommRingCat ⋙
    (CategoryTheory.evaluation (Opens X.toTopCat)ᵒᵖ CommRingCat).obj (op U)
  have h := Limits.IsLimit.conePointUniqueUpToIso_hom_comp
    (Limits.isLimitOfHasProductOfPreservesLimit E
      (fun η : genericPoints X ↦ genericPointStalkPushforwardSheaf X η))
    (CommRingCat.piFanIsLimit
      (fun η : genericPoints X ↦ (genericPointStalkPushforwardSheaf X η).obj.obj (op U)))
    (Discrete.mk η)
  exact ConcreteCategory.congr_hom h s

/-- Drop the terminal factors outside an open and identify the remaining factors with stalks. -/
def genericPointStalkPushforwardSectionsToStalks (U : X.Opens) :
    (∀ η : genericPoints X, (genericPointStalkPushforwardSheaf X η).obj.obj (op U)) →+*
      (∀ η : {η : genericPoints X // η.1 ∈ U}, X.presheaf.stalk η.1.1) :=
  RingHom.pi fun η ↦ ((genericPointStalkPushforwardSectionIso X η.1 U η.2).hom.hom).comp
    (Pi.evalRingHom _ η.1)

/-- The omitted factors are terminal, and the included factors have the displayed inverse. -/
theorem genericPointStalkPushforwardSectionsToStalks_bijective (U : X.Opens) :
    Function.Bijective (genericPointStalkPushforwardSectionsToStalks X U) := by
  classical
  constructor
  · intro s t h
    funext η
    by_cases hη : η.1 ∈ U
    · apply (genericPointStalkPushforwardSectionIso X η U hη).commRingCatIsoToRingEquiv.injective
      exact congr_fun h ⟨η, hη⟩
    · exact (genericPointStalkPushforwardSection_subsingleton X η U hη).elim _ _
  · intro t
    refine ⟨fun η ↦ if hη : η.1 ∈ U then
      (genericPointStalkPushforwardSectionIso X η U hη).inv (t ⟨η, hη⟩) else 0, ?_⟩
    funext η
    change (genericPointStalkPushforwardSectionIso X η.1 U η.2).hom
      ((if hη : η.1.1 ∈ U then
        (genericPointStalkPushforwardSectionIso X η.1 U hη).inv (t ⟨η.1, hη⟩) else 0)) = _
    rw [dif_pos η.2]
    exact ConcreteCategory.congr_hom
      (genericPointStalkPushforwardSectionIso X η.1 U η.2).inv_hom_id _

/-- Actual affine sections of the generic-point pushforward product are the corresponding
minimal-prime stalk product, including the empty affine case. -/
def affineGenericPointStalkPushforwardSectionsEquiv (U : X.affineOpens) :
    (genericPointStalkPushforwardProductSheaf X).obj.obj (op (U : X.Opens)) ≃+*
      (∀ q : minimalPrimes Γ(X, (U : X.Opens)),
        X.presheaf.stalk (GenericPointCoproduct.Affine.genericPointOfMinimalPrime U q).1) :=
  (genericPointStalkPushforwardProductSectionsIso X U.1).commRingCatIsoToRingEquiv |>.trans
    (RingEquiv.ofBijective (genericPointStalkPushforwardSectionsToStalks X U.1)
      (genericPointStalkPushforwardSectionsToStalks_bijective X U.1)) |>.trans
    (RingEquiv.piCongrLeft
      (fun η : {η : genericPoints X // η.1 ∈ (U : X.Opens)} ↦ X.presheaf.stalk η.1.1)
      (GenericPointCoproduct.Affine.affineMinimalPrimesEquivGenericPoints X U)).symm

/-- On a factor containing the generic point the structure morphism is exactly the germ. -/
theorem genericPointStalkPushforwardSectionIso_comp (η : genericPoints X) (U : X.Opens)
    (hη : η.1 ∈ U) :
    (genericPointStalkMap X η).app U ≫
      (genericPointStalkPushforwardSectionIso X η U hη).hom =
        X.presheaf.germ U η.1 hη := by
  rw [Scheme.fromSpecStalk_app hη]
  change X.presheaf.germ U η.1 hη ≫ (Scheme.ΓSpecIso _).inv ≫
    (Spec (X.presheaf.stalk η.1)).presheaf.map (homOfLE le_top).op ≫
      (Spec (X.presheaf.stalk η.1)).presheaf.map
        (eqToIso (genericPointStalkMap_preimage_eq_top X η U hη)).op.symm.hom ≫
          (Scheme.ΓSpecIso _).hom = _
  have hmap :
      (Spec (X.presheaf.stalk η.1)).presheaf.map
          (homOfLE le_top : genericPointStalkMap X η ⁻¹ᵁ U ⟶ ⊤).op ≫
        (Spec (X.presheaf.stalk η.1)).presheaf.map
          (eqToIso (genericPointStalkMap_preimage_eq_top X η U hη)).op.symm.hom = 𝟙 _ := by
    rw [← Functor.map_comp]
    have hcomp : (homOfLE le_top : genericPointStalkMap X η ⁻¹ᵁ U ⟶ ⊤).op ≫
        (eqToIso (genericPointStalkMap_preimage_eq_top X η U hη)).op.symm.hom =
          𝟙 (op (⊤ : (Spec (X.presheaf.stalk η.1)).Opens)) :=
      Subsingleton.elim _ _
    rw [hcomp]
    exact (Spec (X.presheaf.stalk η.1)).presheaf.map_id _
  rw [← Category.assoc _ _ (Scheme.ΓSpecIso _).hom, hmap]
  rw [Category.id_comp, Iso.inv_hom_id, Category.comp_id]

/-- The section identification extends the original affine germ map, coordinate by coordinate. -/
theorem affineGenericPointStalkPushforwardSectionsEquiv_to (U : X.affineOpens)
    (r : Γ(X, (U : X.Opens))) (q : minimalPrimes Γ(X, (U : X.Opens))) :
    affineGenericPointStalkPushforwardSectionsEquiv X U
      ((toGenericPointStalkPushforwardProductSheaf X).hom.app (op (U : X.Opens)) r) q =
        X.presheaf.germ (U : X.Opens)
          (GenericPointCoproduct.Affine.genericPointOfMinimalPrime U q).1
          (GenericPointCoproduct.Affine.genericPointOfMinimalPrime_mem X U q) r := by
  let η := GenericPointCoproduct.Affine.genericPointOfMinimalPrime U q
  let hη := GenericPointCoproduct.Affine.genericPointOfMinimalPrime_mem X U q
  change (genericPointStalkPushforwardSectionIso X η U.1 hη).hom
    ((genericPointStalkPushforwardProductSectionsIso X U.1).hom
      ((toGenericPointStalkPushforwardProductSheaf X).hom.app (op U.1) r) η) = _
  rw [genericPointStalkPushforwardProductSectionsIso_apply]
  have hπ := Limits.Pi.lift_π
    (f := fun η : genericPoints X ↦ genericPointStalkPushforwardSheaf X η)
    (fun η ↦ (⟨(genericPointStalkMap X η).c⟩ :
      X.sheaf ⟶ genericPointStalkPushforwardSheaf X η)) η
  have hπapp := NatTrans.congr_app (congrArg (fun f ↦ f.hom) hπ) (op U.1)
  change (toGenericPointStalkPushforwardProductSheaf X).hom.app (op U.1) ≫
      (Limits.Pi.π (fun η ↦ genericPointStalkPushforwardSheaf X η) η).hom.app (op U.1) =
        (genericPointStalkMap X η).app U.1 at hπapp
  exact (congrArg (fun z ↦ (genericPointStalkPushforwardSectionIso X η U.1 hη).hom z)
    (ConcreteCategory.congr_hom hπapp r)).trans
      (ConcreteCategory.congr_hom
        (genericPointStalkPushforwardSectionIso_comp X η U.1 hη) r)

end AffinePresheafSections

/-- The denominator family used by the meromorphic-function sheaf, viewed as a site-level
localization datum.  This is the fixed total-quotient submonoid, rather than a chosen
isomorphism with a product of generic-point rings. -/
noncomputable def meromorphicFunctionGenericPointComparisonSubmonoid :
    CategoryTheory.Presheaf.SubmonoidPresheaf X.toLocallyRingedSpace.sheaf.presheaf :=
  TopCat.Presheaf.SectionLocalization.ofTopCat
    X.toLocallyRingedSpace.meromorphicFunctionDenominators

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every total-quotient denominator maps to a unit in the generic-point pushforward product.
This is the localization compatibility needed by the universal property; it is a proposition and
does not choose a comparison morphism. -/
theorem meromorphicFunctionGenericPointComparison_mapsDenominatorsToUnits
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) :
    CategoryTheory.Presheaf.SubmonoidPresheaf.MapsToUnits
      (meromorphicFunctionGenericPointComparisonSubmonoid X)
      (toGenericPointStalkPushforwardProductSheaf X).hom := by
  intro U s
  apply (CommRingCat.Limits.isUnit_iff_forall_isUnit _
    (Limits.isLimitOfPreserves
      ((CategoryTheory.evaluation (Opens X.toTopCat)ᵒᵖ CommRingCat).obj U)
      (Limits.isLimitOfPreserves
        (sheafToPresheaf (Opens.grothendieckTopology X.toTopCat) CommRingCat)
        (Limits.limit.isLimit (Discrete.functor
          (fun η : genericPoints X ↦ genericPointStalkPushforwardSheaf X η))))) _).mpr
  intro ⟨η⟩
  change IsUnit ((((Limits.Pi.π
    (fun η : genericPoints X ↦ genericPointStalkPushforwardSheaf X η) η).hom.app U).hom)
      (((toGenericPointStalkPushforwardProductSheaf X).hom.app U).hom s.1))
  have hπ : toGenericPointStalkPushforwardProductSheaf X ≫
      Limits.Pi.π (fun η : genericPoints X ↦ genericPointStalkPushforwardSheaf X η) η =
      (⟨(genericPointStalkMap X η).c⟩ :
        X.sheaf ⟶ genericPointStalkPushforwardSheaf X η) :=
    Limits.Pi.lift_π (f := fun η : genericPoints X ↦ genericPointStalkPushforwardSheaf X η)
      (fun η ↦ (⟨(genericPointStalkMap X η).c⟩ :
        X.sheaf ⟶ genericPointStalkPushforwardSheaf X η)) η
  have hπapp := NatTrans.congr_app (congrArg (fun f ↦ f.hom) hπ) U
  change (toGenericPointStalkPushforwardProductSheaf X).hom.app U ≫
      (Limits.Pi.π (fun η : genericPoints X ↦ genericPointStalkPushforwardSheaf X η) η).hom.app U =
      (genericPointStalkMap X η).c.app U at hπapp
  rw [← ConcreteCategory.comp_apply, hπapp]
  let R := X.presheaf.stalk η.1
  letI : Ring.KrullDimLE 0 R := genericPointStalk_ringKrullDimLE_zero X η
  let Y := Spec (CommRingCat.of R)
  apply Y.toRingedSpace.isUnit_of_isUnit_germ
  intro y hy
  have hyclosed : y = IsLocalRing.closedPoint R := by
    apply PrimeSpectrum.ext
    exact Ring.KrullDimLE.eq_maximalIdeal_of_isPrime y.asIdeal
  have hη : η.1 ∈ U.unop := by
    change (X.fromSpecStalk η.1) y ∈ U.unop at hy
    rwa [hyclosed, Scheme.fromSpecStalk_closedPoint] at hy
  have hsden : s.1 ∈ ⨅ x : U.unop, Submonoid.comap
      (X.presheaf.germ U.unop x.1 x.2).hom (nonZeroDivisors (X.presheaf.stalk x.1)) := s.2
  have hs : X.presheaf.germ U.unop η.1 hη s.1 ∈ nonZeroDivisors R :=
    Submonoid.mem_iInf.mp hsden ⟨η.1, hη⟩
  have hu : IsUnit (X.presheaf.germ U.unop η.1 hη s.1) :=
    (le_isUnit_iff_zero_notMem.mpr (zero_notMem_nonZeroDivisors (M₀ := R))) hs
  have hu' : IsUnit ((X.fromSpecStalk η.1).app U.unop s.1) := by
    rw [Scheme.fromSpecStalk_app hη]
    exact (hu.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).map
      (Y.presheaf.map (homOfLE (show (X.fromSpecStalk η.1) ⁻¹ᵁ U.unop ≤ ⊤ from le_top)).op).hom
  exact hu'.map (Y.presheaf.germ _ y hy).hom

section PresheafComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The comparison before sheafification, with the actual pushforward product as target.
Its components are the localization lifts of the fixed structure-sheaf map. -/
def meromorphicFunctionGenericPointPresheafComparison
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) :
    (meromorphicFunctionGenericPointComparisonSubmonoid X).localizationPresheaf ⟶
      (genericPointStalkPushforwardProductSheaf X).obj where
  app U := CategoryTheory.Presheaf.SubmonoidPresheaf.Universal.liftApp
    (meromorphicFunctionGenericPointComparisonSubmonoid X)
    (toGenericPointStalkPushforwardProductSheaf X).hom
    (meromorphicFunctionGenericPointComparison_mapsDenominatorsToUnits X hweak) U
  naturality U V f := by
    let S := meromorphicFunctionGenericPointComparisonSubmonoid X
    let h := meromorphicFunctionGenericPointComparison_mapsDenominatorsToUnits X hweak
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (S.obj U)
    ext r
    change
      IsLocalization.lift (M := S.obj V) (S := Localization (S.obj V))
        (g := ((toGenericPointStalkPushforwardProductSheaf X).hom.app V).hom)
        (fun s ↦ h s)
        (IsLocalization.map (Localization (S.obj V)) (X.sheaf.presheaf.map f).hom
          (S.map f) (algebraMap (X.sheaf.presheaf.obj U) (Localization (S.obj U)) r)) =
      (genericPointStalkPushforwardProductSheaf X).obj.map f
        (IsLocalization.lift (M := S.obj U) (S := Localization (S.obj U))
          (g := ((toGenericPointStalkPushforwardProductSheaf X).hom.app U).hom)
          (fun s ↦ h s)
          (algebraMap (X.sheaf.presheaf.obj U) (Localization (S.obj U)) r))
    rw [IsLocalization.map_eq, IsLocalization.lift_eq, IsLocalization.lift_eq]
    exact ConcreteCategory.congr_hom
      ((toGenericPointStalkPushforwardProductSheaf X).hom.naturality f) r

/-- The new presheaf comparison extends the structure-sheaf map. -/
@[reassoc]
theorem meromorphicFunctionGenericPointPresheafComparison_fac
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) :
    (meromorphicFunctionGenericPointComparisonSubmonoid X).toLocalizationPresheaf ≫
      meromorphicFunctionGenericPointPresheafComparison X hweak =
        (toGenericPointStalkPushforwardProductSheaf X).hom := by
  ext U r
  exact IsLocalization.lift_eq _ r

/-- Formula on regular numerators for the comparison before sheafification. -/
@[simp]
theorem meromorphicFunctionGenericPointPresheafComparison_algebraMap
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) (U : X.Opens) (r : Γ(X, U)) :
    (meromorphicFunctionGenericPointPresheafComparison X hweak).app (op U)
      (algebraMap Γ(X, U)
        ((meromorphicFunctionGenericPointComparisonSubmonoid X).localizationPresheaf.obj (op U)) r) =
      (toGenericPointStalkPushforwardProductSheaf X).hom.app (op U) r :=
  IsLocalization.lift_eq _ r

/-- Restrictions commute with the new comparison itself. In particular this applies to
any inclusion between affine opens, without invoking the old sheaf comparison. -/
theorem meromorphicFunctionGenericPointPresheafComparison_restrict
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) {U V : X.Opens} (hVU : V ≤ U) :
    (meromorphicFunctionGenericPointComparisonSubmonoid X).localizationPresheaf.map
        (homOfLE hVU).op ≫
      (meromorphicFunctionGenericPointPresheafComparison X hweak).app (op V) =
    (meromorphicFunctionGenericPointPresheafComparison X hweak).app (op U) ≫
      (genericPointStalkPushforwardProductSheaf X).obj.map (homOfLE hVU).op :=
  (meromorphicFunctionGenericPointPresheafComparison X hweak).naturality _

end PresheafComparison

/-- The canonical meromorphic-function comparison, obtained by the total-quotient localization
universal property from the componentwise structure-sheaf map. -/
noncomputable def meromorphicFunctionGenericPointComparison
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) :
    X.toLocallyRingedSpace.meromorphicFunctionSheaf ⟶
      genericPointStalkPushforwardProductSheaf X :=
  ⟨sheafifyLift (Opens.grothendieckTopology X.toTopCat)
    (meromorphicFunctionGenericPointPresheafComparison X hweak)
    (genericPointStalkPushforwardProductSheaf X).property⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine open, the stalkwise meromorphic denominators are exactly the
non-zero-divisors of the ring of sections. No finiteness assumption is needed. -/
theorem meromorphicFunctionDenominators_eq_nonZeroDivisors_of_isAffineOpen
    (U : X.Opens) (hU : IsAffineOpen U) :
    X.toLocallyRingedSpace.meromorphicFunctionDenominators.obj (op U) =
      nonZeroDivisors Γ(X, U) := by
  ext s
  change (s ∈ ⨅ x : U, Submonoid.comap (X.presheaf.germ U x.1 x.2).hom
    (nonZeroDivisors (X.presheaf.stalk x.1))) ↔ s ∈ nonZeroDivisors Γ(X, U)
  simp only [Submonoid.mem_iInf, Submonoid.mem_comap]
  constructor
  · intro hs
    rw [mem_nonZeroDivisors_iff_right]
    intro b hb
    apply TopCat.Presheaf.section_ext X.sheaf U b 0
    intro x hx
    rw [map_zero]
    apply (mem_nonZeroDivisors_iff_right.mp (hs ⟨x, hx⟩))
    change X.presheaf.germ U x hx b * X.presheaf.germ U x hx s = 0
    rw [← map_mul, hb, map_zero]
  · intro hs x
    letI : Algebra Γ(X, U) (X.presheaf.stalk x.1) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf x
    letI : IsLocalization.AtPrime (X.presheaf.stalk x.1)
        (hU.primeIdealOf x).asIdeal := hU.isLocalization_stalk x
    exact IsLocalization.nonZeroDivisors_le_comap
      (S := X.presheaf.stalk x.1) (M := (hU.primeIdealOf x).asIdeal.primeCompl) hs

section AffinePresheafComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The actual sections of the generic-point pushforward product form the total quotient
ring of an affine chart. The algebra is the fixed structure-sheaf map. -/
theorem affineGenericPointStalkPushforwardSections_isLocalization
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) (U : X.affineOpens) :
    @IsLocalization Γ(X, (U : X.Opens)) _ (nonZeroDivisors Γ(X, (U : X.Opens)))
      ((genericPointStalkPushforwardProductSheaf X).obj.obj (op U.1)) _
      ((toGenericPointStalkPushforwardProductSheaf X).hom.app (op U.1)).hom.toAlgebra := by
  letI : Algebra Γ(X, U.1)
      ((genericPointStalkPushforwardProductSheaf X).obj.obj (op U.1)) :=
    ((toGenericPointStalkPushforwardProductSheaf X).hom.app (op U.1)).hom.toAlgebra
  letI := (GenericPointCoproduct.Affine.affineGenericPointStalkProductMap_isLocalization
    X hweak U).1
  let e : (genericPointStalkPushforwardProductSheaf X).obj.obj (op U.1) ≃ₐ[Γ(X, U.1)]
      (∀ q : minimalPrimes Γ(X, U.1),
        X.presheaf.stalk (GenericPointCoproduct.Affine.genericPointOfMinimalPrime U q).1) :=
    { affineGenericPointStalkPushforwardSectionsEquiv X U with
      commutes' := fun r ↦ by
        funext q
        exact affineGenericPointStalkPushforwardSectionsEquiv_to X U r q }
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors Γ(X, U.1)) e.symm

/-- The component of the localization-presheaf comparison is an isomorphism on every affine
open. This is certified before sheafification, with no additional zero-divisor premise. -/
theorem meromorphicFunctionGenericPointPresheafComparison_app_isIso
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) (U : X.Opens) (hU : IsAffineOpen U) :
    IsIso ((meromorphicFunctionGenericPointPresheafComparison X hweak).app (op U)) := by
  let S := meromorphicFunctionGenericPointComparisonSubmonoid X
  let R := X.sheaf.presheaf.obj (op U)
  let A := (genericPointStalkPushforwardProductSheaf X).obj.obj (op U)
  letI : Algebra R A :=
    ((toGenericPointStalkPushforwardProductSheaf X).hom.app (op U)).hom.toAlgebra
  letI : IsLocalization (nonZeroDivisors R) A :=
    affineGenericPointStalkPushforwardSections_isLocalization X hweak ⟨U, hU⟩
  have hden : S.obj (op U) = nonZeroDivisors R :=
    meromorphicFunctionDenominators_eq_nonZeroDivisors_of_isAffineOpen X U hU
  letI : IsLocalization (S.obj (op U)) A := by
    rw [hden]
    infer_instance
  rw [ConcreteCategory.isIso_iff_bijective]
  exact IsLocalization.bijective (S.obj (op U))
    ((meromorphicFunctionGenericPointPresheafComparison X hweak).app (op U)).hom
    (IsLocalization.lift_comp _)

/-- The affine presheaf comparison equipped with its certified unique inverse. -/
def meromorphicFunctionGenericPointPresheafComparisonAppIso
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) (U : X.Opens) (hU : IsAffineOpen U) :
    (meromorphicFunctionGenericPointComparisonSubmonoid X).localizationPresheaf.obj (op U) ≅
      (genericPointStalkPushforwardProductSheaf X).obj.obj (op U) :=
  @asIso _ _ _ _ ((meromorphicFunctionGenericPointPresheafComparison X hweak).app (op U))
    (meromorphicFunctionGenericPointPresheafComparison_app_isIso X hweak U hU)

end AffinePresheafComparison

section SheafComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The sheaf comparison extends the actual localization-presheaf comparison. -/
@[reassoc]
theorem meromorphicFunctionGenericPointComparison_toSheafify
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) :
    toSheafify (Opens.grothendieckTopology X.toTopCat)
        (meromorphicFunctionGenericPointComparisonSubmonoid X).localizationPresheaf ≫
      (meromorphicFunctionGenericPointComparison X hweak).hom =
        meromorphicFunctionGenericPointPresheafComparison X hweak :=
  toSheafify_sheafifyLift _ _ _

/-- This is the original localization-sheaf lift; only its naturality proof was made explicit. -/
theorem meromorphicFunctionGenericPointComparison_eq_localizationSheaf_lift
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) :
    meromorphicFunctionGenericPointComparison X hweak =
      CategoryTheory.Presheaf.SubmonoidPresheaf.LocalizationSheaf.lift
        (meromorphicFunctionGenericPointComparisonSubmonoid X)
        (toGenericPointStalkPushforwardProductSheaf X)
        (meromorphicFunctionGenericPointComparison_mapsDenominatorsToUnits X hweak) := rfl

/-- The sheaf comparison agrees with the original structure-sheaf morphism. -/
@[reassoc]
theorem meromorphicFunctionGenericPointComparison_fac
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) :
    X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom ≫
      meromorphicFunctionGenericPointComparison X hweak =
        toGenericPointStalkPushforwardProductSheaf X := by
  apply Sheaf.hom_ext
  have hnat := toSheafify_naturality
    (J := Opens.grothendieckTopology X.toTopCat)
    (η := (meromorphicFunctionGenericPointComparisonSubmonoid X).toLocalizationPresheaf)
  change (X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom ≫ _ = _
  rw [← show (meromorphicFunctionGenericPointComparisonSubmonoid X).toLocalizationPresheaf ≫
      toSheafify (Opens.grothendieckTopology X.toTopCat)
        (meromorphicFunctionGenericPointComparisonSubmonoid X).localizationPresheaf =
      X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom from hnat.trans rfl]
  rw [Category.assoc, meromorphicFunctionGenericPointComparison_toSheafify,
    meromorphicFunctionGenericPointPresheafComparison_fac]

/-- The presheaf comparison is an isomorphism on stalks because affine opens form a basis. -/
theorem meromorphicFunctionGenericPointPresheafComparison_stalk_isIso
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) (x : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
      (meromorphicFunctionGenericPointPresheafComparison X hweak)) := by
  apply TopCat.Presheaf.stalkFunctor_map_isIso_of_isBasis X.isBasis_affineOpens
    (meromorphicFunctionGenericPointPresheafComparison X hweak) _ x
  intro U hU
  exact meromorphicFunctionGenericPointPresheafComparison_app_isIso X hweak U hU

/-- The canonical generic-point comparison is invertible, as checked on the affine basis
before sheafification and hence on all stalks. -/
theorem meromorphicFunctionGenericPointComparison_isIso
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) :
    IsIso (meromorphicFunctionGenericPointComparison X hweak) := by
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro x
  let T := (meromorphicFunctionGenericPointComparisonSubmonoid X).localizationPresheaf
  let unit := toSheafify (Opens.grothendieckTopology X.toTopCat) T
  letI : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat x).map unit) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat T
  have h := congrArg (fun f ↦ (TopCat.Presheaf.stalkFunctor CommRingCat x).map f)
    (meromorphicFunctionGenericPointComparison_toSheafify X hweak)
  rw [Functor.map_comp] at h
  haveI : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
      (meromorphicFunctionGenericPointPresheafComparison X hweak)) :=
    meromorphicFunctionGenericPointPresheafComparison_stalk_isIso X hweak x
  haveI : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat x).map unit ≫
      (TopCat.Presheaf.stalkFunctor CommRingCat x).map
        (meromorphicFunctionGenericPointComparison X hweak).hom) := by
    rw [show unit = toSheafify (Opens.grothendieckTopology X.toTopCat) T from rfl,
      h]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((TopCat.Presheaf.stalkFunctor CommRingCat x).map unit)
    ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
      (meromorphicFunctionGenericPointComparison X hweak).hom)

/-- The canonical generic-point comparison together with its unique inverse. -/
noncomputable def meromorphicFunctionGenericPointComparisonIso
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) :
    X.toLocallyRingedSpace.meromorphicFunctionSheaf ≅
      genericPointStalkPushforwardProductSheaf X :=
  @asIso _ _ _ _ (meromorphicFunctionGenericPointComparison X hweak)
    (meromorphicFunctionGenericPointComparison_isIso X hweak)

end SheafComparison

/-- The generic-point comparison is characterized by its compatibility with
`𝒪_X → 𝒦_X`, component by component. This is an existence statement in `Prop`;
it does not select an isomorphism as data. -/
theorem meromorphicFunctionSheaf_existsUnique_genericPointComparison
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) :
    ∃! e : X.toLocallyRingedSpace.meromorphicFunctionSheaf ≅
        genericPointStalkPushforwardProductSheaf X,
      ∀ η : genericPoints X,
        X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom ≫ e.hom ≫
            Limits.Pi.π (fun η ↦ genericPointStalkPushforwardSheaf X η) η =
          toGenericPointStalkPushforwardProductSheaf X ≫
            Limits.Pi.π (fun η ↦ genericPointStalkPushforwardSheaf X η) η := sorry

/-- Under finite-component and weak-association hypotheses, the meromorphic-function sheaf is
isomorphic to the product of the direct images of its generic-point local rings. -/
theorem meromorphicFunctionSheaf_iso_genericPointStalkPushforwardProduct
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) :
    IsIsomorphic X.toLocallyRingedSpace.meromorphicFunctionSheaf
      (genericPointStalkPushforwardProductSheaf X) := by
  exact ⟨meromorphicFunctionGenericPointComparisonIso X hweak⟩

/-- Under finite-component and weak-association hypotheses, the meromorphic-function algebra is
quasi-coherent as a module over the structure sheaf. -/
theorem meromorphicFunctionSheaf_isQuasicoherent
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) :
    ((restrictionAlong X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).obj
      (SheafOfModules.unit
        (ringSheaf (Opens.grothendieckTopology X.toTopCat)
          X.toLocallyRingedSpace.meromorphicFunctionSheaf) :
        ringedSiteModuleCategory (Opens.grothendieckTopology X.toTopCat)
          X.toLocallyRingedSpace.meromorphicFunctionSheaf)).IsQuasicoherent := sorry

namespace Scheme

/-- The sheaf of meromorphic functions, bundled as a quasi-coherent algebra over the structure
sheaf. -/
noncomputable def meromorphicFunctionQcAlgebra
    (X : Scheme.{u}) [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) : X.QcAlgebraUnder :=
  ⟨Under.mk X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom,
    meromorphicFunctionSheaf_isQuasicoherent X hweak⟩

end Scheme

/-- The submonoid of the local ring at `x` consisting of germs represented locally by
meromorphic-function denominators. -/
noncomputable def meromorphicDenominatorStalk (X : Scheme.{u}) (x : X) :
    Submonoid (X.presheaf.stalk x) :=
  ⨆ (U : X.Opens) (hx : x ∈ U),
    Submonoid.map (X.presheaf.germ U x hx).hom
      ((X.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op U))

/-- If the weakly associated points are generic points of irreducible components and
quasi-compact opens have finitely many irreducible components, the local meromorphic
denominators are exactly the non-zero-divisors. -/
theorem meromorphicDenominatorStalk_eq_nonZeroDivisors
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) (x : X) :
    meromorphicDenominatorStalk X x = nonZeroDivisors (X.presheaf.stalk x) := by
  classical
  -- Local instance justification (proof-local temporary data): the affine structure sheaf
  -- module is transported to the unit module for the quasi-coherence argument.
  letI : (SheafOfModules.unit X.ringCatSheaf : X.Modules).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (Limits.coproductUniqueIso
        (fun _ : PUnit ↦ SheafOfModules.unit X.ringCatSheaf))
      (inferInstanceAs
        ((SheafOfModules.free (R := X.ringCatSheaf) PUnit).IsQuasicoherent))
  have weaklyAssociatedPrimes_subset_minimalPrimes
      (U : X.Opens) (hU : IsAffineOpen U) :
      weaklyAssociatedPrimes Γ(X, U) Γ(X, U) ⊆ minimalPrimes Γ(X, U) :=
    affine_weaklyAssociatedPrimes_subset_minimalPrimes X hweak U hU
  apply le_antisymm
  · refine iSup_le fun U ↦ iSup_le fun hxU ↦ ?_
    rintro z ⟨s, hs, rfl⟩
    change s ∈ ⨅ y : U, Submonoid.comap
      (X.presheaf.germ U y.1 y.2).hom
        (nonZeroDivisors (X.presheaf.stalk y.1)) at hs
    exact Submonoid.mem_iInf.mp hs ⟨x, hxU⟩
  · intro z hz
    obtain ⟨W, hxW, t, rfl⟩ := X.presheaf.exists_germ_eq z
    obtain ⟨U, hU, hxU, hUW⟩ :=
      exists_isAffineOpen_mem_and_subset (U := W) (x := x) hxW
    let s : Γ(X, U) := X.presheaf.map (homOfLE hUW).op t
    have hsGerm : X.presheaf.germ U x hxU s = X.presheaf.germ W x hxW t := by
      exact X.presheaf.germ_res_apply (homOfLE hUW) x hxU t
    rw [← hsGerm] at hz ⊢
    let p := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
    -- Local instance justification (proof-local temporary data): this is the selected
    -- affine-open stalk algebra used to compare sections with the stalk at `x`.
    letI : Algebra Γ(X, U) (X.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
    -- Local instance justification (defeq pin): this is the localization structure at
    -- the prime ideal selected from the affine-open point `x`.
    letI : IsLocalization.AtPrime (X.presheaf.stalk x) p :=
      hU.isLocalization_stalk ⟨x, hxU⟩
    have hbad (q : minimalPrimes Γ(X, U)) (hsq : s ∈ q.1) : ¬ q.1 ≤ p := by
      intro hqp
      have hdis : Disjoint (p.primeCompl : Set Γ(X, U)) (q.1 : Set Γ(X, U)) :=
        Set.disjoint_compl_left_iff_subset.mpr hqp
      have hqmap : q.1.map (algebraMap Γ(X, U) (X.presheaf.stalk x)) ∈
          minimalPrimes (X.presheaf.stalk x) := by
        have hqmap' : q.1.map (algebraMap Γ(X, U) (X.presheaf.stalk x)) ∈
            ((⊥ : Ideal Γ(X, U)).map
              (algebraMap Γ(X, U) (X.presheaf.stalk x))).minimalPrimes := by
          rw [IsLocalization.minimalPrimes_map p.primeCompl]
          change Ideal.under Γ(X, U)
            (q.1.map (algebraMap Γ(X, U) (X.presheaf.stalk x))) ∈
              minimalPrimes Γ(X, U)
          rw [IsLocalization.under_map_of_isPrime_disjoint p.primeCompl
            (X.presheaf.stalk x) q.2.1.1 hdis]
          exact q.2
        simpa using hqmap'
      exact (notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
        (Ideal.mem_map_of_mem (algebraMap Γ(X, U) (X.presheaf.stalk x)) hsq) hqmap) hz
    -- Local instance justification (proof-local temporary data): the finite indexing type
    -- of minimal primes is needed for the product used to choose a denominator.
    letI : Fintype (minimalPrimes Γ(X, U)) :=
      (Scheme.affineOpen_sections_finite_minimalPrimes ⟨U, hU⟩).fintype
    choose a haQ haP using fun q : {q : minimalPrimes Γ(X, U) // s ∈ q.1} ↦
      Set.not_subset.mp (hbad q.1 q.2)
    let f : Γ(X, U) := ∏ q : {q : minimalPrimes Γ(X, U) // s ∈ q.1}, a q
    have hfnot : f ∉ p := by
      intro hf
      change (∏ q : {q : minimalPrimes Γ(X, U) // s ∈ q.1}, a q) ∈ p at hf
      rw [Ideal.IsPrime.prod_mem_iff] at hf
      obtain ⟨q, -, hq⟩ := hf
      exact haP q hq
    let V : X.Opens := X.basicOpen f
    have hV : IsAffineOpen V := hU.basicOpen f
    have hxV : x ∈ V := by
      rw [Scheme.mem_basicOpen X f x hxU]
      change IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk x) f)
      exact IsLocalization.map_units (M := p.primeCompl)
        (S := X.presheaf.stalk x) ⟨f, hfnot⟩
    let sV : Γ(X, V) := X.presheaf.map (homOfLE (X.basicOpen_le f)).op s
    have hsV : sV ∈ nonZeroDivisors Γ(X, V) := by
      rw [mem_nonZeroDivisors_iff_right]
      intro b hsb
      by_contra hb
      have hsUnion : sV ∈ ⋃ q ∈ weaklyAssociatedPrimes Γ(X, V) Γ(X, V), q := by
        rw [weaklyAssociatedPrimes.biUnion_eq_zero_divisors]
        refine ⟨b, hb, ?_⟩
        change sV * b = 0
        rw [mul_comm]
        exact hsb
      simp only [Set.mem_iUnion] at hsUnion
      obtain ⟨q, hqweak, hsq⟩ := hsUnion
      have hqmin : q ∈ minimalPrimes Γ(X, V) :=
        weaklyAssociatedPrimes_subset_minimalPrimes V hV hqweak
      -- Local instance justification (defeq pin): the basic-open localization identifies
      -- sections on `V` with the localization of sections on the affine open `U`.
      letI : IsLocalization.Away f Γ(X, V) := hU.isLocalization_basicOpen f
      let qU : Ideal Γ(X, U) := Ideal.under Γ(X, U) q
      have hqUmin : qU ∈ minimalPrimes Γ(X, U) := by
        have hqmin' : q ∈ ((⊥ : Ideal Γ(X, U)).map
            (algebraMap Γ(X, U) Γ(X, V))).minimalPrimes := by simpa using hqmin
        rw [IsLocalization.minimalPrimes_map (Submonoid.powers f) Γ(X, V)] at hqmin'
        exact hqmin'
      have hsU : s ∈ qU := by
        rw [Ideal.mem_under]
        exact hsq
      have hfU : f ∉ qU := by
        have hd : Disjoint (Submonoid.powers f : Set Γ(X, U)) (qU : Set Γ(X, U)) :=
          (IsLocalization.disjoint_under_iff (Submonoid.powers f) Γ(X, V) q).mpr
            hqmin.isPrime.ne_top
        exact fun h ↦ Set.disjoint_left.mp hd (Submonoid.mem_powers f) h
      let qbad : {q : minimalPrimes Γ(X, U) // s ∈ q.1} := ⟨⟨qU, hqUmin⟩, hsU⟩
      apply hfU
      -- Local instance justification (proof-local temporary data): the prime ideal `qU`
      -- obtained in the contradiction argument is used for the prime-product criterion.
      letI : qU.IsPrime := hqUmin.isPrime
      change (∏ q : {q : minimalPrimes Γ(X, U) // s ∈ q.1}, a q) ∈ qU
      rw [Ideal.IsPrime.prod_mem_iff]
      exact ⟨qbad, Finset.mem_univ _, haQ qbad⟩
    have hle :
        Submonoid.map (X.presheaf.germ V x hxV).hom
            ((X.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op V)) ≤
          meromorphicDenominatorStalk X x :=
      le_iSup_of_le V (le_iSup_of_le hxV le_rfl)
    apply hle
    refine ⟨sV, ?_, ?_⟩
    · refine (LocallyRingedSpace.mem_meromorphicFunctionDenominators_iff
        (X := X.toLocallyRingedSpace) sV).2 ?_
      intro y
      -- Local instance justification (proof-local temporary data): this is the selected
      -- affine-open stalk algebra for the point `y`.
      letI : Algebra Γ(X, V) (X.presheaf.stalk y.1) :=
        TopCat.Presheaf.algebra_section_stalk X.presheaf y
      -- Local instance justification (defeq pin): this is the stalk localization at the
      -- prime ideal selected by the affine open `V` and point `y`.
      letI : IsLocalization.AtPrime (X.presheaf.stalk y.1)
          (hV.primeIdealOf y).asIdeal := hV.isLocalization_stalk y
      change algebraMap Γ(X, V) (X.presheaf.stalk y.1) sV ∈
        nonZeroDivisors (X.presheaf.stalk y.1)
      apply IsLocalization.map_nonZeroDivisors_le
        (R := Γ(X, V)) (S := X.presheaf.stalk y.1)
        (hV.primeIdealOf y).asIdeal.primeCompl
      exact ⟨sV, hsV, rfl⟩
    · exact X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le f)) x hxV s

/-- At every point, the meromorphic-function stalk is a localization of the local ring at its
non-zero-divisors. -/
theorem meromorphicStalk_isLocalization
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) (x : X) :
    IsLocalization (nonZeroDivisors (X.presheaf.stalk x))
      (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk x) := by
  rw [← meromorphicDenominatorStalk_eq_nonZeroDivisors X hweak x]
  let T := X.toLocallyRingedSpace.meromorphicFunctionDenominators
  have hsub :
      TopCat.Presheaf.SectionLocalization.stalkSubmonoid
          (TopCat.Presheaf.SectionLocalization.ofTopCat T) x =
        meromorphicDenominatorStalk X x := by
    apply le_antisymm
    · rintro z ⟨U, hxU, s, rfl⟩
      have hle :
          Submonoid.map (X.presheaf.germ U x hxU).hom
              (X.toLocallyRingedSpace.meromorphicFunctionDenominators.obj (op U)) ≤
            meromorphicDenominatorStalk X x :=
        le_iSup_of_le U (le_iSup_of_le hxU le_rfl)
      exact hle ⟨s.1, s.2, rfl⟩
    · refine iSup_le fun U ↦ iSup_le fun hxU ↦ ?_
      rintro z ⟨s, hs, rfl⟩
      exact ⟨U, hxU, ⟨s, hs⟩, rfl⟩
  let unit := (TopCat.Presheaf.stalkFunctor CommRingCat x).map
    (CategoryTheory.toSheafify
      (Opens.grothendieckTopology X.toLocallyRingedSpace.toTopCat)
      T.localizationPresheaf)
  -- Local instance justification (defeq pin): the stalk-to-sheafification map is an
  -- isomorphism used to transport the localization structure to the meromorphic stalk.
  letI : IsIso unit := by
    dsimp only [unit]
    exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
      x CommRingCat T.localizationPresheaf
  let e := asIso unit
  let eAlg : ((TopCat.Presheaf.stalkFunctor CommRingCat x).obj
        T.localizationPresheaf) ≃ₐ[X.presheaf.stalk x]
      X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk x :=
    { e.commRingCatIsoToRingEquiv with
      commutes' := fun r ↦ by
        have hnat : T.toLocalizationPresheaf ≫
              CategoryTheory.toSheafify
                (Opens.grothendieckTopology X.toLocallyRingedSpace.toTopCat)
                T.localizationPresheaf =
            X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom := by
          have h := CategoryTheory.toSheafify_naturality
            (J := Opens.grothendieckTopology X.toLocallyRingedSpace.toTopCat)
            (η := X.toLocallyRingedSpace.presheaf.toTotalQuotientPresheaf)
          exact h.trans rfl
        change e.hom.hom
            (((TopCat.Presheaf.stalkFunctor CommRingCat x).map
              T.toLocalizationPresheaf).hom r) =
          ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
            X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom).hom r
        simp only [e, asIso_hom, unit]
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        exact congrArg
          (fun f ↦ ((TopCat.Presheaf.stalkFunctor CommRingCat x).map f).hom r) hnat }
  -- Local instance justification (defeq pin): the stalk of the section-localization
  -- presheaf carries its canonical localization structure for the final transport.
  letI : IsLocalization
      (TopCat.Presheaf.SectionLocalization.stalkSubmonoid
        (TopCat.Presheaf.SectionLocalization.ofTopCat T) x)
      ((TopCat.Presheaf.stalkFunctor CommRingCat x).obj T.localizationPresheaf) :=
    TopCat.Presheaf.SectionLocalization.stalkIsLocalizationOfTopCat T x
  rw [← hsub]
  exact IsLocalization.isLocalization_of_algEquiv
    (TopCat.Presheaf.SectionLocalization.stalkSubmonoid
      (TopCat.Presheaf.SectionLocalization.ofTopCat T) x) eAlg



set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- On an affine open, meromorphic functions form the localization of regular functions at the
non-zero-divisors. -/
theorem meromorphicSections_isLocalization_of_isAffineOpen
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (U : X.Opens) (hU : IsAffineOpen U) :
    IsLocalization (nonZeroDivisors Γ(X, U))
      (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.obj (op U)) := by
  let R := Γ(X, U)
  let A := (genericPointStalkPushforwardProductSheaf X).obj.obj (op U)
  letI : Algebra R A :=
    ((toGenericPointStalkPushforwardProductSheaf X).hom.app (op U)).hom.toAlgebra
  letI : IsLocalization (nonZeroDivisors R) A :=
    affineGenericPointStalkPushforwardSections_isLocalization X hweak ⟨U, hU⟩
  haveI : IsIso (meromorphicFunctionGenericPointComparison X hweak) :=
    meromorphicFunctionGenericPointComparison_isIso X hweak
  haveI : IsIso (meromorphicFunctionGenericPointComparison X hweak).hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf
      (Opens.grothendieckTopology X.toTopCat) CommRingCat).map
        (meromorphicFunctionGenericPointComparison X hweak)))
  let e : X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.obj (op U) ≃ₐ[R] A :=
    { (asIso ((meromorphicFunctionGenericPointComparison X hweak).hom.app
        (op U))).commRingCatIsoToRingEquiv with
      commutes' := fun r ↦ by
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (congrArg (fun f ↦ f.hom)
            (meromorphicFunctionGenericPointComparison_fac X hweak)) (op U)) r }
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors R) e.symm

/-- The rational-to-meromorphic comparison is uniquely characterized by restriction to
every dense-open representative. In particular its forward ring map is bijective.
This proposition does not choose global extensions as data. -/
theorem rationalFunctionRing_existsUnique_meromorphicComparison
    (X : Scheme.{u}) [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) :
    ∃! e : X.rationalFunctionRing ≅ X.toLocallyRingedSpace.meromorphicFunctions,
      ∀ (U : Scheme.RationalFunction.DenseOpenIndex X)
        (s : Scheme.RationalFunction.sections X U),
        X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.map
            (homOfLE (show U.1 ≤ ⊤ from le_top)).op
            (e.hom (Scheme.RationalFunction.stage X U s)) =
          (X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom.app (op U.1)) s := sorry

/-- Under finite-component and weak-association hypotheses, the rational-function ring is
isomorphic to the ring of global meromorphic functions. -/
theorem rationalFunctionRing_iso_meromorphicFunctions
    (X : Scheme.{u}) [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X) :
    IsIsomorphic X.rationalFunctionRing X.toLocallyRingedSpace.meromorphicFunctions := by
  obtain ⟨e, _, _⟩ := rationalFunctionRing_existsUnique_meromorphicComparison X hweak
  exact ⟨e⟩

end AlgebraicGeometry
