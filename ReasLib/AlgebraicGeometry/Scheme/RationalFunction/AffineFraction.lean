module

public import ReasLib.AlgebraicGeometry.Scheme.RationalFunction.GenericPoints
public import ReasLib.RingTheory.Localization.TotalQuotient.Product
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Rational functions on reduced Noetherian affine charts

Every component generic germ is sent through the canonical residue-field and fraction-ring
maps. The native finite-minimal-prime total-quotient equivalence combines these coordinates,
without assuming the chart is integral.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry nonZeroDivisors
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.RationalFunction

variable (T : Scheme.{u}) [IsAffine T]

/-- The scheme point associated with an actual minimal prime of the affine section ring. -/
def componentPoint (q : minimalPrimes Γ(T, ⊤)) : T :=
  T.isoSpec.inv ⟨q.val, q.property.1.1⟩

set_option backward.isDefEq.respectTransparency false in
/-- The component point is an actual generic point. -/
theorem componentPoint_generic (q : minimalPrimes Γ(T, ⊤)) :
    componentPoint T q ∈ genericPoints T := by
  let p : PrimeSpectrum Γ(T, ⊤) := ⟨q.val, q.property.1.1⟩
  have hp : closure ({p} : Set (Spec (CommRingCat.of Γ(T, ⊤)))) ∈
      irreducibleComponents (Spec (CommRingCat.of Γ(T, ⊤))) := by
    apply PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mp
    rw [PrimeSpectrum.vanishingIdeal_singleton]
    exact q.property
  let e := T.isoSpec.inv.homeomorph
  have h := image_mem_irreducibleComponents_of_isPreirreducible_fiber e
    e.continuous e.isOpenMap
    (fun _ ↦ (Set.subsingleton_singleton.preimage e.injective).isPreirreducible)
    e.surjective hp
  rw [e.image_closure, Set.image_singleton] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The component points obtained from minimal primes include every generic point. -/
theorem componentPoint_surjective (η : genericPoints T) :
    ∃ q : minimalPrimes Γ(T, ⊤), componentPoint T q = η.val := by
  let e := T.isoSpec.hom.homeomorph
  have h := image_mem_irreducibleComponents_of_isPreirreducible_fiber e
    e.continuous e.isOpenMap
    (fun _ ↦ (Set.subsingleton_singleton.preimage e.injective).isPreirreducible)
    e.surjective η.property
  rw [e.image_closure, Set.image_singleton] at h
  have hp : (T.isoSpec.hom η.val).asIdeal ∈ minimalPrimes Γ(T, ⊤) := by
    have hp := PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr h
    change PrimeSpectrum.vanishingIdeal {T.isoSpec.hom η.val} ∈ _ at hp
    rwa [PrimeSpectrum.vanishingIdeal_singleton] at hp
  refine ⟨⟨_, hp⟩, ?_⟩
  change T.isoSpec.inv (T.isoSpec.hom η.val) = η.val
  exact Scheme.hom_inv_apply T.isoSpec η.val

/-- The residue field at a component generic point maps canonically to the component fraction
field by the native Spec residue-field isomorphism. -/
def componentResidueMap (q : minimalPrimes Γ(T, ⊤)) :
    T.residueField (componentPoint T q) →+* FractionRing (Γ(T, ⊤) ⧸ q.val) :=
  (FractionRing.algEquiv (A := Γ(T, ⊤) ⧸ q.val) q.val.ResidueField).symm.toRingHom.comp
    ((Spec.residueFieldIso (CommRingCat.of Γ(T, ⊤)) ⟨q.val, q.property.1.1⟩).hom.hom.comp
      (T.isoSpec.inv.residueFieldMap ⟨q.val, q.property.1.1⟩).hom)

set_option backward.isDefEq.respectTransparency false in
/-- The component comparison sends evaluation of a global section to its quotient class. -/
theorem componentResidueMap_Γevaluation (q : minimalPrimes Γ(T, ⊤)) (r : Γ(T, ⊤)) :
    componentResidueMap T q (T.Γevaluation (componentPoint T q) r) =
      algebraMap (Γ(T, ⊤) ⧸ q.val) (FractionRing (Γ(T, ⊤) ⧸ q.val))
        (Ideal.Quotient.mk q.val r) := by
  let R := CommRingCat.of Γ(T, ⊤)
  let p : Spec R := ⟨q.val, q.property.1.1⟩
  haveI : IsIso T.isoSpec.hom.appTop := by
    change IsIso (Scheme.Γ.map T.isoSpec.hom.op)
    infer_instance
  have hi : T.isoSpec.inv.appTop = (Scheme.ΓSpecIso R).inv := by
    apply (cancel_mono T.isoSpec.hom.appTop).mp
    rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop,
      Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]
    exact (Scheme.ΓSpecIso R).inv_hom_id.symm
  have hp : (Spec.residueFieldIso R p).hom
      ((Spec R).Γevaluation p ((Scheme.ΓSpecIso R).inv r)) =
        algebraMap Γ(T, ⊤) q.val.ResidueField r := by
    have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Spec.algebraMap_residueFieldIso_inv R p)) r
    have h' : (Spec.residueFieldIso R p).inv (algebraMap Γ(T, ⊤) q.val.ResidueField r) =
        (Spec R).Γevaluation p ((Scheme.ΓSpecIso R).inv r) := h
    refine (congrArg (fun a ↦ (Spec.residueFieldIso R p).hom a) h'.symm).trans ?_
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Spec.residueFieldIso R p).inv_hom_id) _
  change (FractionRing.algEquiv (A := Γ(T, ⊤) ⧸ q.val) q.val.ResidueField).symm
    ((Spec.residueFieldIso R p).hom
      (T.isoSpec.inv.residueFieldMap p (T.Γevaluation (T.isoSpec.inv p) r))) = _
  rw [Scheme.Γevaluation_naturality_apply, hi]
  exact (congrArg (FractionRing.algEquiv (A := Γ(T, ⊤) ⧸ q.val)
    q.val.ResidueField).symm hp).trans
      ((FractionRing.algEquiv (A := Γ(T, ⊤) ⧸ q.val) q.val.ResidueField).symm.commutes
        (Ideal.Quotient.mk q.val r))

variable [IsLocallyNoetherian T]

local instance : IsNoetherianRing Γ(T, ⊤) :=
  IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top T⟩

local instance : NoetherianSpace T := noetherianSpace_of_isAffine

local instance : Finite (irreducibleComponents T) :=
  NoetherianSpace.finite_irreducibleComponents.to_subtype

/-- The actual component fractions of a rational function. -/
def componentFractions : Scheme.RationalFunction T →+*
    ∀ q : minimalPrimes Γ(T, ⊤), FractionRing (Γ(T, ⊤) ⧸ q.val) :=
  RingHom.pi fun q ↦ (componentResidueMap T q).comp
    ((Pi.evalRingHom (fun η : genericPoints T ↦ T.residueField η.val)
      ⟨componentPoint T q, componentPoint_generic T q⟩).comp
      T.rationalFunctionRingToPiResidueField)

/-- A dense-open representative computes by its germ at the corresponding component point. -/
theorem componentFractions_stage (U : DenseOpenIndex T) (s : sections T U)
    (q : minimalPrimes Γ(T, ⊤)) (hq : componentPoint T q ∈ U.val) :
    componentFractions T (stage T U s) q =
      componentResidueMap T q (T.residue (componentPoint T q)
        (T.presheaf.germ U.val (componentPoint T q) hq s)) := by
  change componentResidueMap T q
    (T.rationalFunctionRingToPiResidueField (stage T U s)
      ⟨componentPoint T q, componentPoint_generic T q⟩) = _
  rw [Scheme.rationalFunctionRingToPiResidueField_apply,
    Scheme.rationalFunctionRingToPiStalk_stage_apply T U s
      ⟨componentPoint T q, componentPoint_generic T q⟩ hq]

variable [AlgebraicGeometry.IsReduced T]

/-- The canonical total-quotient value assembled from all component fractions. -/
def toTotalQuotient : Scheme.RationalFunction T →+* FractionRing Γ(T, ⊤) :=
  (Localization.totalQuotientEquivFractionRingPi Γ(T, ⊤)
    (minimalPrimes.finite_of_isNoetherianRing Γ(T, ⊤))).symm.toRingHom.comp
      (componentFractions T)

/-- Computation of the assembled total-quotient value. -/
theorem toTotalQuotient_apply (a : Scheme.RationalFunction T) :
    toTotalQuotient T a =
      (Localization.totalQuotientEquivFractionRingPi Γ(T, ⊤)
        (minimalPrimes.finite_of_isNoetherianRing Γ(T, ⊤))).symm (componentFractions T a) := rfl

/-- The assembled value has exactly the supplied generic fraction in every component. -/
theorem toTotalQuotient_component (a : Scheme.RationalFunction T)
    (q : minimalPrimes Γ(T, ⊤)) :
    Localization.totalQuotientToFractionRingPi Γ(T, ⊤) (toTotalQuotient T a) q =
      componentFractions T a q := by
  exact congrFun ((Localization.totalQuotientEquivFractionRingPi Γ(T, ⊤)
    (minimalPrimes.finite_of_isNoetherianRing Γ(T, ⊤))).apply_symm_apply
      (componentFractions T a)) q

/-- The affine comparison agrees with the canonical map on global sections. -/
theorem toTotalQuotient_stage_top (r : Γ(T, ⊤)) :
    toTotalQuotient T (stage T ⟨⊤, dense_univ⟩ r) =
      algebraMap Γ(T, ⊤) (FractionRing Γ(T, ⊤)) r := by
  apply (Localization.totalQuotientToFractionRingPi_bijective Γ(T, ⊤)
    (minimalPrimes.finite_of_isNoetherianRing Γ(T, ⊤))).injective
  funext q
  rw [toTotalQuotient_component, componentFractions_stage T ⟨⊤, dense_univ⟩ r q trivial,
    Localization.totalQuotientToFractionRingPi_apply]
  exact componentResidueMap_Γevaluation T q r

/-- Generic component values determine an affine rational function. -/
theorem toTotalQuotient_injective : Function.Injective (toTotalQuotient T) := by
  intro a b hab
  apply T.rationalFunctionRingToPiResidueField_injective
  funext η
  obtain ⟨q, hq⟩ := componentPoint_surjective T η
  have hc : componentFractions T a q = componentFractions T b q := by
    rw [← toTotalQuotient_component, ← toTotalQuotient_component, hab]
  have h := (componentResidueMap T q).injective hc
  change T.rationalFunctionRingToPiResidueField a
      ⟨componentPoint T q, componentPoint_generic T q⟩ =
    T.rationalFunctionRingToPiResidueField b
      ⟨componentPoint T q, componentPoint_generic T q⟩ at h
  have hη : (⟨componentPoint T q, componentPoint_generic T q⟩ : genericPoints T) = η :=
    Subtype.ext hq
  rwa [hη] at h

/-- Affine comparison commutes with an open scheme map whose map on global
sections preserves nonzerodivisors. Clearing a single denominator reduces the
comparison to the calculation on global sections. -/
theorem toTotalQuotient_pullbackOfIsOpenMap
    {U V : Scheme.{u}} [IsAffine U] [IsAffine V]
    [IsLocallyNoetherian U] [IsLocallyNoetherian V]
    [AlgebraicGeometry.IsReduced U] [AlgebraicGeometry.IsReduced V]
    (q : U ⟶ V) (hopen : IsOpenMap q)
    (hreg : nonZeroDivisors Γ(V, ⊤) ≤
      Submonoid.comap q.appTop.hom (nonZeroDivisors Γ(U, ⊤)))
    (f : Scheme.RationalFunction V) :
    toTotalQuotient U (pullbackOfIsOpenMap q hopen f) =
      Localization.totalQuotientMap q.appTop.hom hreg (toTotalQuotient V f) := by
  let t := Localization.totalQuotientMap q.appTop.hom hreg
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors Γ(V, ⊤)) (toTotalQuotient V f)
  have hclear : f * stage V ⟨⊤, dense_univ⟩ s.val = stage V ⟨⊤, dense_univ⟩ r := by
    apply toTotalQuotient_injective V
    rw [map_mul, toTotalQuotient_stage_top, toTotalQuotient_stage_top, ← hrs]
    exact IsLocalization.mk'_spec _ r s
  have hp := congrArg (fun a ↦ toTotalQuotient U (pullbackOfIsOpenMap q hopen a)) hclear
  simp only [map_mul, pullbackOfIsOpenMap_stage_top, toTotalQuotient_stage_top] at hp
  have ht : t (toTotalQuotient V f) *
      algebraMap Γ(U, ⊤) (FractionRing Γ(U, ⊤)) (q.appTop s.val) =
        algebraMap Γ(U, ⊤) (FractionRing Γ(U, ⊤)) (q.appTop r) := by
    rw [← Localization.totalQuotientMap_apply q.appTop.hom hreg s.val,
      ← Localization.totalQuotientMap_apply q.appTop.hom hreg r]
    change t (toTotalQuotient V f) * t (algebraMap _ _ s.val) = t (algebraMap _ _ r)
    rw [← map_mul, ← hrs, IsLocalization.mk'_spec]
  exact (IsLocalization.map_units (FractionRing Γ(U, ⊤))
    (⟨q.appTop s.val, hreg s.property⟩ : nonZeroDivisors Γ(U, ⊤))).mul_right_cancel
      (hp.trans ht.symm)


end AlgebraicGeometry.Scheme.RationalFunction
