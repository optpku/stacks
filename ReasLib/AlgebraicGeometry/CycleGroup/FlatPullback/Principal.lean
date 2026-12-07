module

import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.GenericPoint
import ReasLib.RingTheory.CohenMacaulay.Module.Multiplicity
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MonicSpan
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.FlatPullback.Principal
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Fundamental
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Principal.Dimension
public import ReasLib.AlgebraicGeometry.ChowGroup
public import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField.Units

/-!
# Flat pullback of principal cycles by irreducible components

This file records the decomposition of the flat pullback of a principal divisor into
generic-multiplicity-weighted principal cycles on the irreducible components of the source.
It also supplies affine-line elimination over an integral base: restriction to a dense affine
open, a monic equation on a further dense principal open, its scheme-theoretic pullback square,
and its principal-cycle computation in both ungraded and fixed-degree cycles.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped Pointwise

noncomputable section

universe u

namespace AlgebraicGeometry.CycleGroup

/-- The generic-fibre algebra step in affine-line elimination: a nonzero prime ideal
in the polynomial ring over a field is cut out by a monic irreducible polynomial.
In the geometric application the field is the function field of the integral base.
Spreading this equation to a dense open, and computing its divisor there, are separate steps. -/
theorem affineLine_field_prime_monic {K : Type u} [Field K]
    (I : Ideal (Polynomial K)) [I.IsPrime] (hI : I ≠ ⊥) :
    ∃ P : Polynomial K, P.Monic ∧ Irreducible P ∧ I = Ideal.span {P} := by
  obtain ⟨P, hP, hspan⟩ := Polynomial.exists_monic_span I hI
  have hprime : (Ideal.span {P}).IsPrime := hspan ▸ inferInstance
  exact ⟨P, hP, ((Ideal.span_singleton_prime hP.ne_zero).mp hprime).irreducible, hspan⟩

/-- A dominant map from an irreducible scheme has a nonempty scheme-theoretic generic
fibre. No quasi-compactness or finite-type hypothesis is needed for this step. -/
theorem affineLine_genericFiber_nonempty {W Y : Scheme.{u}}
    [IrreducibleSpace W] [IrreducibleSpace Y] (p : W ⟶ Y) [IsDominant p] :
    Nonempty (p.fiber (genericPoint Y)) := by
  have hη : p (genericPoint W) = genericPoint Y := by
    apply ((genericPoint_spec Y).eq _).symm
    simpa only [Set.image_univ, p.denseRange.closure_range] using
      (genericPoint_spec W).image p.continuous
  obtain ⟨w, hw⟩ := (p.range_fiberι (genericPoint Y)).symm ▸
    (show genericPoint W ∈ p ⁻¹' {genericPoint Y} from hη)
  exact ⟨w⟩

/-- The ideal of a proper integral subscheme of an affine line which dominates the integral
base remains a nonzero prime ideal on the generic fibre. Dominance is expressed by contraction
to the coefficient ring being zero. -/
theorem affineLine_genericIdeal_prime_ne_bot
    {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (I : Ideal (Polynomial R)) [I.IsPrime]
    (hdom : I.comap Polynomial.C = ⊥) (hI : I ≠ ⊥) :
    (I.map (Polynomial.mapRingHom (algebraMap R K))).IsPrime ∧
      I.map (Polynomial.mapRingHom (algebraMap R K)) ≠ ⊥ := by
  letI := Polynomial.algebra R K
  letI := Polynomial.isLocalization (nonZeroDivisors R) K
  have hd : Disjoint
      (((nonZeroDivisors R).map (Polynomial.C : R →+* Polynomial R)) : Set (Polynomial R))
      (I : Set (Polynomial R)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨r, hr, rfl⟩ hmem
    have hz : r = 0 := by
      have : r ∈ I.comap Polynomial.C := hmem
      simpa only [hdom, Ideal.mem_bot] using this
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hr) hz
  constructor
  · exact IsLocalization.isPrime_of_isPrime_disjoint
      ((nonZeroDivisors R).map Polynomial.C) (Polynomial K) I inferInstance hd
  · exact (Ideal.map_eq_bot_iff_of_injective
      (Polynomial.map_injective _ (IsFractionRing.injective R K))).not.mpr hI

/-- A monic equation which generates the generic-fibre ideal already generates the ideal
on the base where it is defined and belongs to the ideal. This is equality of ideals, hence
retains the scheme structure rather than merely the underlying zero locus. -/
theorem affineLine_ideal_eq_span_of_monic_genericEquation
    {R K : Type u} [CommRing R] [CommRing K]
    (φ : R →+* K) (hφ : Function.Injective φ)
    (I : Ideal (Polynomial R)) (P : Polynomial R) (hP : P.Monic) (hPI : P ∈ I)
    (hgen : I.map (Polynomial.mapRingHom φ) = Ideal.span {P.map φ}) :
    I = Ideal.span {P} := by
  apply le_antisymm
  · intro Q hQ
    apply Ideal.mem_span_singleton.mpr
    apply (Polynomial.map_dvd_map φ hφ hP).mp
    apply Ideal.mem_span_singleton.mp
    rw [← hgen]
    exact Ideal.mem_map_of_mem _ hQ
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hPI)

/-- Normalize a polynomial on the principal open where its leading coefficient is invertible.
The inverse is the explicit fraction `1 / leadingCoeff`, not a chosen equation. -/
def affineLine_localEquation {R : Type u} [CommRing R] (f : Polynomial R) :
    Polynomial (Localization.Away f.leadingCoeff) :=
  f.map (algebraMap R (Localization.Away f.leadingCoeff)) *
    Polynomial.C (IsLocalization.Away.invSelf f.leadingCoeff)

/-- The explicit normalized equation is monic on that principal open. -/
theorem affineLine_localEquation_monic {R : Type u} [CommRing R] [IsDomain R]
    (f : Polynomial R) (hf : f ≠ 0) : (affineLine_localEquation f).Monic := by
  letI := Localization.Away.isDomain (Polynomial.leadingCoeff_ne_zero.mpr hf)
  apply Polynomial.monic_mul_C_of_leadingCoeff_mul_eq_one
  rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _
    (IsLocalization.Away.algebraMap_isUnit f.leadingCoeff).ne_zero]
  exact IsLocalization.Away.mul_invSelf f.leadingCoeff

/-- The principal open used for normalization is nonempty and dense in the integral base. -/
theorem affineLine_localEquation_denseOpen {R : Type u} [CommRing R] [IsDomain R]
    (f : Polynomial R) (hf : f ≠ 0) :
    (PrimeSpectrum.basicOpen f.leadingCoeff : Set (PrimeSpectrum R)).Nonempty ∧
      Dense (PrimeSpectrum.basicOpen f.leadingCoeff : Set (PrimeSpectrum R)) := by
  have hne : (PrimeSpectrum.basicOpen f.leadingCoeff : Set (PrimeSpectrum R)).Nonempty := by
    refine ⟨⊥, ?_⟩
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  exact ⟨hne, (PrimeSpectrum.basicOpen f.leadingCoeff).isOpen.dense hne⟩

set_option backward.isDefEq.respectTransparency false in
/-- After inverting one nonzero coefficient, the ideal of a proper integral subscheme of
an affine line dominating its integral affine base is generated by the explicit monic equation.
Equality of ideals records the closed subscheme structure. No Noetherian hypothesis is needed.
This is the affine algebra step; identifying these rings with geometric restrictions is separate. -/
theorem affineLine_exists_principalOpen_equation
    {R : Type u} [CommRing R] [IsDomain R]
    (I : Ideal (Polynomial R)) [I.IsPrime]
    (hdom : I.comap Polynomial.C = ⊥) (hI : I ≠ ⊥) :
    ∃ f : Polynomial R, f ∈ I ∧ f ≠ 0 ∧
      (affineLine_localEquation f).Monic ∧
      I.map (Polynomial.mapRingHom (algebraMap R (Localization.Away f.leadingCoeff))) =
        Ideal.span {affineLine_localEquation f} ∧
      (Ideal.span {affineLine_localEquation f}).IsPrime := by
  let K := FractionRing R
  letI := Polynomial.algebra R K
  letI := Polynomial.isLocalization (nonZeroDivisors R) K
  obtain ⟨hprime, hnonzero⟩ := affineLine_genericIdeal_prime_ne_bot (K := K) I hdom hI
  letI := hprime
  obtain ⟨P, hP, _, hspan⟩ :=
    affineLine_field_prime_monic (I.map (Polynomial.mapRingHom (algebraMap R K))) hnonzero
  have hPI : P ∈ I.map (Polynomial.mapRingHom (algebraMap R K)) := by
    rw [hspan]
    exact Ideal.subset_span (Set.mem_singleton P)
  obtain ⟨⟨⟨f, hf⟩, s⟩, heq⟩ :=
    (IsLocalization.mem_map_algebraMap_iff
      ((nonZeroDivisors R).map Polynomial.C) (Polynomial K)).mp hPI
  obtain ⟨a, ha, has⟩ := s.2
  have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
  have hfmap : f.map (algebraMap R K) = P * Polynomial.C (algebraMap R K a) := by
    change P * s.1.map (algebraMap R K) = f.map (algebraMap R K) at heq
    rw [← has, Polynomial.map_C] at heq
    exact heq.symm
  have hlca : f.leadingCoeff = a := by
    apply IsFractionRing.injective R K
    have h := congrArg Polynomial.leadingCoeff hfmap
    rw [Polynomial.leadingCoeff_map_of_injective (IsFractionRing.injective R K),
      Polynomial.leadingCoeff_mul_C_of_isUnit
        (isUnit_iff_ne_zero.mpr (by
          simpa only [map_zero] using (IsFractionRing.injective R K).ne ha0)),
      hP.leadingCoeff, one_mul] at h
    exact h
  have hflc : f.leadingCoeff ≠ 0 := hlca.symm ▸ ha0
  have hf0 : f ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hflc
  let A := Localization.Away f.leadingCoeff
  letI : IsDomain A := Localization.Away.isDomain hflc
  let φ : A →+* K := IsLocalization.Away.lift f.leadingCoeff
    (isUnit_iff_ne_zero.mpr (by
      simpa only [map_zero] using (IsFractionRing.injective R K).ne hflc))
  have hcomm : φ.comp (algebraMap R A) = algebraMap R K :=
    IsLocalization.Away.lift_comp _ _
  have hφ : Function.Injective φ := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers f.leadingCoeff) A φ
    intro x hx
    have hx0 : x = 0 := IsFractionRing.injective R K (by
      simpa only [← RingHom.comp_apply, hcomm, map_zero] using hx)
    simp [hx0]
  have hscalar : algebraMap R K f.leadingCoeff *
      φ (IsLocalization.Away.invSelf f.leadingCoeff) = 1 := by
    rw [← RingHom.congr_fun hcomm f.leadingCoeff, RingHom.comp_apply, ← map_mul,
      IsLocalization.Away.mul_invSelf, map_one]
  have hPeq : (affineLine_localEquation f).map φ = P := by
    have hfmap' : f.map (algebraMap R K) =
        P * Polynomial.C (algebraMap R K f.leadingCoeff) := by
      simpa only [hlca] using hfmap
    rw [affineLine_localEquation, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_map, hcomm, hfmap', mul_assoc, ← Polynomial.C_mul,
      hscalar, Polynomial.C_1, mul_one]
  have hprimeLocal : (Ideal.span {affineLine_localEquation f}).IsPrime := by
    haveI : (Ideal.span {P}).IsPrime := hspan ▸ hprime
    have hcomap : (Ideal.span {P}).comap (Polynomial.mapRingHom φ) =
        Ideal.span {affineLine_localEquation f} := by
      ext Q
      change Q.map φ ∈ Ideal.span {P} ↔ Q ∈ Ideal.span {affineLine_localEquation f}
      constructor
      · intro h
        apply Ideal.mem_span_singleton.mpr
        apply (Polynomial.map_dvd_map φ hφ (affineLine_localEquation_monic f hf0)).mp
        rw [hPeq]
        exact Ideal.mem_span_singleton.mp h
      · intro h
        apply Ideal.mem_span_singleton.mpr
        rw [← hPeq]
        exact (Polynomial.map_dvd_map φ hφ (affineLine_localEquation_monic f hf0)).mpr
          (Ideal.mem_span_singleton.mp h)
    exact hcomap ▸ inferInstance
  refine ⟨f, hf, hf0, affineLine_localEquation_monic f hf0, ?_, hprimeLocal⟩
  apply affineLine_ideal_eq_span_of_monic_genericEquation φ hφ _ _
    (affineLine_localEquation_monic f hf0)
  · exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hf)
  · have hcomp : (Polynomial.mapRingHom φ).comp
        (Polynomial.mapRingHom (algebraMap R A)) =
        Polynomial.mapRingHom (algebraMap R K) := by
      apply RingHom.ext
      intro Q
      change (Q.map (algebraMap R A)).map φ = Q.map (algebraMap R K)
      rw [Polynomial.map_map, hcomm]
    rw [Ideal.map_map, hcomp, hspan, hPeq]

/-- A proper closed integral subscheme of an affine line dominating the integral base
has an affine quotient model whose defining prime contracts to zero and is nonzero.
The isomorphism is required to commute with the given closed immersion. This is a proposition,
not a choice of coordinate data from an unproved existence assertion. -/
theorem affineLine_dominant_closed_ideal
    {R : Type u} [CommRing R] [IsDomain R] {W : Scheme.{u}} [IsIntegral W]
    (i : W ⟶ Spec (CommRingCat.of (Polynomial R))) [IsClosedImmersion i]
    [IsDominant (i ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)))]
    (hproper : ¬ IsIso i) :
    ∃ (I : Ideal (Polynomial R)) (_ : I.IsPrime),
      I.comap Polynomial.C = ⊥ ∧ I ≠ ⊥ ∧
      ∃ e : W ≅ Spec (CommRingCat.of (Polynomial R ⧸ I)),
        i = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp (inferInstance : IsClosedImmersion i)
  letI : Nonempty (Spec (CommRingCat.of (Polynomial R ⧸ I))) :=
    ⟨e.hom (genericPoint W)⟩
  letI : IsIntegral (Spec (CommRingCat.of (Polynomial R ⧸ I))) :=
    isIntegral_of_isOpenImmersion e.inv
  letI : IsDomain (Polynomial R ⧸ I) :=
    (affine_isIntegral_iff (CommRingCat.of (Polynomial R ⧸ I))).mp inferInstance
  have hprime : I.IsPrime := by
    simpa only [Ideal.mk_ker] using RingHom.ker_isPrime (Ideal.Quotient.mk I)
  have hI : I ≠ ⊥ := by
    intro hzero
    have hinj : Function.Injective (Ideal.Quotient.mk I) :=
      (RingHom.injective_iff_ker_eq_bot (Ideal.Quotient.mk I)).mpr
        (by simpa only [Ideal.mk_ker] using hzero)
    haveI : IsIso (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
      isIso_SpecMap_iff.mpr ⟨hinj, Ideal.Quotient.mk_surjective⟩
    apply hproper
    rw [he]
    infer_instance
  let q := Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp
    (Polynomial.C : R →+* Polynomial R)))
  have hq : i ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) =
      e.hom ≫ q := by
    rw [he, Category.assoc, ← Spec.map_comp]
    rfl
  haveI : IsDominant (e.hom ≫ q) := hq ▸ inferInstance
  haveI : IsDominant q := IsDominant.of_comp e.hom q
  have hd : DenseRange (PrimeSpectrum.comap ((Ideal.Quotient.mk I).comp
      (Polynomial.C : R →+* Polynomial R))) := q.denseRange
  have hker := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mp hd
  have hdom : I.comap Polynomial.C = ⊥ := by
    apply le_antisymm _ bot_le
    simpa only [← RingHom.comap_ker, Ideal.mk_ker, nilradical_eq_zero, Ideal.zero_eq_bot] using hker
  exact ⟨I, hprime, hdom, hI, e, he⟩

/-- Localization of a quotient models the base change of its closed immersion.
All four maps are the specified ring maps. -/
theorem affineLine_quotient_baseChange
    {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
    (M : Submonoid B) [IsLocalization M A] (I : Ideal B) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap (B ⧸ I) (A ⧸ I.map (algebraMap B A)))))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap B A)))))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
      (Spec.map (CommRingCat.ofHom (algebraMap B A))) := by
  letI := IsLocalization.of_surjective M A
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (I.map (algebraMap B A))) Ideal.Quotient.mk_surjective
    rfl (by simp)
  apply isPullback_SpecMap_of_isPushout
  exact CommRingCat.isPushout_of_isLocalization
    (Ideal.Quotient.mk I) (Ideal.Quotient.mk (I.map (algebraMap B A))) rfl M

/-- On a nonempty dense principal open of an integral affine base, a proper dominant
closed integral subscheme of the affine line is the closed subscheme defined by the normalized
monic equation. The pullback square specifies equality as closed subschemes, not just point sets. -/
theorem affineLine_dominant_closed_equation
    {R : Type u} [CommRing R] [IsDomain R] {W : Scheme.{u}} [IsIntegral W]
    (i : W ⟶ Spec (CommRingCat.of (Polynomial R))) [IsClosedImmersion i]
    [IsDominant (i ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)))]
    (hproper : ¬ IsIso i) :
    ∃ (f : Polynomial R) (_ : f ≠ 0),
      (affineLine_localEquation f).Monic ∧
      (Ideal.span {affineLine_localEquation f}).IsPrime ∧
      ∃ j : Spec (CommRingCat.of
          (Polynomial (Localization.Away f.leadingCoeff) ⧸
            Ideal.span {affineLine_localEquation f})) ⟶ W,
        IsPullback
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
            (Ideal.span {affineLine_localEquation f})))) j
          (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom
            (algebraMap R (Localization.Away f.leadingCoeff))))) i := by
  obtain ⟨I, hprime, hdom, hI, e, he⟩ := affineLine_dominant_closed_ideal i hproper
  letI := hprime
  obtain ⟨f, _, hf, hmonic, hEq, hprimeLocal⟩ :=
    affineLine_exists_principalOpen_equation I hdom hI
  refine ⟨f, hf, hmonic, hprimeLocal, ?_⟩
  let A := Localization.Away f.leadingCoeff
  letI := Polynomial.algebra R A
  letI := Polynomial.isLocalization (Submonoid.powers f.leadingCoeff) A
  have hs := affineLine_quotient_baseChange (A := Polynomial A)
    ((Submonoid.powers f.leadingCoeff).map Polynomial.C) I
  have hs' : ∃ j : Spec (CommRingCat.of
        (Polynomial A ⧸ I.map (Polynomial.mapRingHom (algebraMap R A)))) ⟶
        Spec (CommRingCat.of (Polynomial R ⧸ I)),
      IsPullback
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (I.map (Polynomial.mapRingHom (algebraMap R A)))))) j
        (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap R A))))
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := ⟨_, hs.flip⟩
  rw [hEq] at hs'
  obtain ⟨j, hj⟩ := hs'
  refine ⟨j ≫ e.inv, ?_⟩
  apply hj.of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _)
  · simp
  · simp
  · simp
  · simp [he]

/-- Dominance survives restriction to an open of the base of the relative affine line.
The restricted source is the canonical pullback, so this applies to non-affine bases too. -/
theorem affineLine_restrict_isDominant
    {Y W : Scheme.{u}} (i : W ⟶ 𝔸(ULift.{u} (Fin 1); Y))
    [IsDominant (i ≫ 𝔸(ULift.{u} (Fin 1); Y) ↘ Y)] (U : Y.Opens) :
    IsDominant (CategoryTheory.Limits.pullback.snd i
      (AffineSpace.map (ULift.{u} (Fin 1)) U.ι) ≫
        𝔸(ULift.{u} (Fin 1); U.toScheme) ↘ U.toScheme) := by
  exact IsZariskiLocalAtTarget.of_isPullback
    ((IsPullback.of_hasPullback i _).paste_vert (AffineSpace.isPullback_map U.ι))
    inferInstance

/-- A nonempty open of the base has nonempty integral inverse image in a dominant
integral closed subscheme of the relative affine line. -/
theorem affineLine_restrict_isIntegral
    {Y W : Scheme.{u}} [IsIntegral W] (i : W ⟶ 𝔸(ULift.{u} (Fin 1); Y))
    [IsDominant (i ≫ 𝔸(ULift.{u} (Fin 1); Y) ↘ Y)]
    (U : Y.Opens) (hU : (U : Set Y).Nonempty) :
    IsIntegral (CategoryTheory.Limits.pullback i
      (AffineSpace.map (ULift.{u} (Fin 1)) U.ι)) := by
  letI : Nonempty U := hU.to_subtype
  let g := AffineSpace.map (ULift.{u} (Fin 1)) U.ι
  let p := CategoryTheory.Limits.pullback.snd i g ≫
    𝔸(ULift.{u} (Fin 1); U.toScheme) ↘ U.toScheme
  letI : IsDominant p := affineLine_restrict_isDominant i U
  letI : Nonempty ↥(CategoryTheory.Limits.pullback i g) :=
    p.denseRange.nonempty_iff.mpr (inferInstance : Nonempty U)
  letI : IsOpenImmersion g :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map U.ι).flip inferInstance
  exact isIntegral_of_isOpenImmersion (CategoryTheory.Limits.pullback.fst i g)

/-- A proper integral closed subscheme of the relative affine line remains proper over
any nonempty open of an integral base. Reducedness excludes a thickening with full support. -/
theorem affineLine_restrict_not_isIso
    {Y W : Scheme.{u}} [IsIntegral Y]
    (i : W ⟶ 𝔸(ULift.{u} (Fin 1); Y)) [IsClosedImmersion i]
    (hproper : ¬ IsIso i) (U : Y.Opens) (hU : (U : Set Y).Nonempty) :
    ¬ IsIso (CategoryTheory.Limits.pullback.snd i
      (AffineSpace.map (ULift.{u} (Fin 1)) U.ι)) := by
  intro hiso
  letI : Nonempty U := hU.to_subtype
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  let g := AffineSpace.map (ULift.{u} (Fin 1)) U.ι
  letI : IsOpenImmersion g :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map U.ι).flip inferInstance
  letI : IsIso (CategoryTheory.Limits.pullback.snd i g) := hiso
  have hsubset : Set.range g ⊆ Set.range i := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨w, hw⟩ := (CategoryTheory.Limits.pullback.snd i g).surjective a
    refine ⟨CategoryTheory.Limits.pullback.fst i g w, ?_⟩
    change (CategoryTheory.Limits.pullback.fst i g ≫ i) w = g a
    rw [CategoryTheory.Limits.pullback.condition]
    change g (CategoryTheory.Limits.pullback.snd i g w) = g a
    rw [hw]
  have hd : Dense (Set.range g) :=
    g.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty g)
  letI : IsDominant i := ⟨hd.mono hsubset⟩
  letI : Surjective i :=
    surjective_of_isDominant_of_isClosed_range i i.isClosedEmbedding.isClosed_range
  exact hproper (isIso_of_isClosedImmersion_of_surjective i)

set_option backward.isDefEq.respectTransparency false in
/-- Over an arbitrary integral base, restrict to a nonempty dense affine open and use
its canonical affine-space coordinates. On a further dense principal open the given closed
subscheme is defined scheme-theoretically by a monic prime equation.
The source is the actual open restriction of `W` to the affine line over `U`; the coordinate
isomorphism is built from `isoOfIsAffine`, restriction of sections, and `uniqueAlgEquiv`.
All coordinate data occur inside this proposition, without choosing new library data. -/
theorem affineLine_dominant_closed_equation_of_isIntegral
    {Y W : Scheme.{u}} [IsIntegral Y] [IsIntegral W]
    (i : W ⟶ 𝔸(ULift.{u} (Fin 1); Y)) [IsClosedImmersion i]
    [IsDominant (i ≫ 𝔸(ULift.{u} (Fin 1); Y) ↘ Y)] (hproper : ¬ IsIso i) :
    ∃ (U : Y.Opens) (hU : IsAffineOpen U),
      (U : Set Y).Nonempty ∧ Dense (U : Set Y) ∧
      letI : IsAffine U.toScheme := hU
      let R := Γ(Y, U)
      let V := (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) ⁻¹ᵁ U
      let eV := (isPullback_morphismRestrict
        (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) U).flip.isoIsPullback _ _
          (AffineSpace.isPullback_map U.ι)
      let e := AffineSpace.isoOfIsAffine (ULift.{u} (Fin 1)) U.toScheme ≪≫
        Scheme.Spec.mapIso (MvPolynomial.mapEquiv (ULift.{u} (Fin 1))
          U.topIso.symm.commRingCatIsoToRingEquiv).toCommRingCatIso.op ≪≫
        Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).symm.toRingEquiv.toCommRingCatIso.op
      ∃ (f : Polynomial R) (_ : f ≠ 0),
        (affineLine_localEquation f).Monic ∧
        (Ideal.span {affineLine_localEquation f}).IsPrime ∧
        ∃ j : Spec (CommRingCat.of
            (Polynomial (Localization.Away f.leadingCoeff) ⧸
              Ideal.span {affineLine_localEquation f})) ⟶
            (i ⁻¹ᵁ V).toScheme,
          IsPullback
            (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
              (Ideal.span {affineLine_localEquation f})))) j
            (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom
              (algebraMap R (Localization.Away f.leadingCoeff)))))
            ((i ∣_ V) ≫ eV.hom ≫ e.hom) := by
  obtain ⟨U, hU, hyU, _⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint Y ∈ (⊤ : Y.Opens) from trivial)
  have hne : (U : Set Y).Nonempty := ⟨genericPoint Y, hyU⟩
  refine ⟨U, hU, hne, U.isOpen.dense hne, ?_⟩
  letI : IsAffine U.toScheme := hU
  letI : Nonempty U := hne.to_subtype
  let R := Γ(Y, U)
  let e := AffineSpace.isoOfIsAffine (ULift.{u} (Fin 1)) U.toScheme ≪≫
    Scheme.Spec.mapIso (MvPolynomial.mapEquiv (ULift.{u} (Fin 1))
      U.topIso.symm.commRingCatIsoToRingEquiv).toCommRingCatIso.op ≪≫
    Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).symm.toRingEquiv.toCommRingCatIso.op
  let g := AffineSpace.map (ULift.{u} (Fin 1)) U.ι
  let iU := CategoryTheory.Limits.pullback.snd i g ≫ e.hom
  letI : IsIntegral (CategoryTheory.Limits.pullback i g) :=
    affineLine_restrict_isIntegral i U hne
  have he : e.inv ≫ 𝔸(ULift.{u} (Fin 1); U.toScheme) ↘ U.toScheme =
      Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) ≫
        hU.isoSpec.inv := by
    simp only [e, Iso.trans_inv, Category.assoc, AffineSpace.isoOfIsAffine_inv_over]
    simp only [IsAffineOpen.isoSpec, Iso.trans_inv]
    simp only [← Category.assoc]
    congr 1
    change (Spec.map (CommRingCat.ofHom
        (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.map U.topIso.hom.hom))) ≫
        Spec.map (CommRingCat.ofHom MvPolynomial.C) =
      Spec.map (CommRingCat.ofHom Polynomial.C) ≫ Spec.map U.topIso.hom
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    simp [MvPolynomial.uniqueAlgEquiv] <;> rfl
  have he' : e.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) =
      𝔸(ULift.{u} (Fin 1); U.toScheme) ↘ U.toScheme ≫ hU.isoSpec.hom := by
    rw [← Iso.eq_inv_comp, ← Category.assoc, he]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  letI : IsDominant (iU ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))) := by
    dsimp [iU]
    rw [Category.assoc, he', ← Category.assoc]
    letI := affineLine_restrict_isDominant i U
    infer_instance
  have hproperU : ¬ IsIso iU := by
    intro h
    letI : IsIso iU := h
    haveI : IsIso (CategoryTheory.Limits.pullback.snd i g) :=
      (isIso_comp_right_iff (CategoryTheory.Limits.pullback.snd i g) e.hom).mp h
    exact affineLine_restrict_not_isIso i hproper U hne inferInstance
  letI : IsClosedImmersion iU := by
    dsimp [iU]
    infer_instance
  obtain ⟨f, hf, hmonic, hprime, j, hj⟩ :=
    affineLine_dominant_closed_equation (R := R) iU hproperU
  let V := (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) ⁻¹ᵁ U
  let eV := (isPullback_morphismRestrict
    (𝔸(ULift.{u} (Fin 1); Y) ↘ Y) U).flip.isoIsPullback _ _
      (AffineSpace.isPullback_map U.ι)
  have hs : IsPullback (i ⁻¹ᵁ V).ι ((i ∣_ V) ≫ eV.hom) i g := by
    apply (isPullback_morphismRestrict i V).flip.of_iso
      (Iso.refl _) (Iso.refl _) eV (Iso.refl _)
    · simp
    · simp
    · simp
    · simp [eV, g, V]
  let eW := (IsPullback.of_hasPullback i g).isoIsPullback _ _ hs
  refine ⟨f, hf, hmonic, hprime, j ≫ eW.hom, ?_⟩
  have heW : eW.hom ≫ ((i ∣_ V) ≫ eV.hom) =
      CategoryTheory.Limits.pullback.snd i g :=
    IsPullback.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback i g) hs
  apply hj.of_iso (Iso.refl _) (Iso.refl _) eW (Iso.refl _)
  · simp <;> rfl
  · simp
  · simp <;> rfl
  · simp only [Iso.refl_hom, Category.comp_id]
    change CategoryTheory.Limits.pullback.snd i g ≫ e.hom =
      eW.hom ≫ ((i ∣_ V) ≫ eV.hom ≫ e.hom)
    calc
      _ = (eW.hom ≫ ((i ∣_ V) ≫ eV.hom)) ≫ e.hom := by rw [heW]
      _ = _ := by simp only [Category.assoc]

/-- A nonzero polynomial defines an actual unit in the function field of the affine line.
The value is its canonical image in the generic-point stalk. -/
def affineLine_polynomialUnit {R : Type u} [CommRing R] [IsDomain R]
    (P : Polynomial R) (hP : P ≠ 0) :
    (Spec (CommRingCat.of (Polynomial R))).functionFieldˣ := by
  let B := CommRingCat.of (Polynomial R)
  letI : Algebra B (Spec B).functionField :=
    (StructureSheaf.toStalk B (genericPoint (Spec B))).hom.toAlgebra
  letI : IsFractionRing B (Spec B).functionField := functionField_isFractionRing_of_affine B
  exact Units.mk0 (algebraMap B (Spec B).functionField P)
    (by simpa only [map_zero] using
      (IsFractionRing.injective B (Spec B).functionField).ne hP)

/-- The polynomial unit has the specified polynomial as its rational-function value. -/
@[simp] theorem affineLine_polynomialUnit_val {R : Type u} [CommRing R] [IsDomain R]
    (P : Polynomial R) (hP : P ≠ 0) :
    (affineLine_polynomialUnit P hP :
      (Spec (CommRingCat.of (Polynomial R))).functionField) =
      (StructureSheaf.toStalk (CommRingCat.of (Polynomial R))
        (genericPoint (Spec (CommRingCat.of (Polynomial R))))).hom P := by
  simp only [affineLine_polynomialUnit, Units.val_mk0]
  rfl

/-- The polynomial rational function factors through its value in every local ring. -/
theorem affineLine_polynomialUnit_val_stalk {R : Type u} [CommRing R] [IsDomain R]
    (P : Polynomial R) (hP : P ≠ 0) (x : Spec (CommRingCat.of (Polynomial R))) :
    algebraMap ((Spec (CommRingCat.of (Polynomial R))).presheaf.stalk x)
        (Spec (CommRingCat.of (Polynomial R))).functionField
        ((StructureSheaf.toStalk (Polynomial R) x).hom P) =
      (affineLine_polynomialUnit P hP :
        (Spec (CommRingCat.of (Polynomial R))).functionField) := by
  rw [affineLine_polynomialUnit_val]
  exact ConcreteCategory.congr_hom
    (StructureSheaf.toStalk_stalkSpecializes
      ((genericPoint_spec (Spec (CommRingCat.of (Polynomial R)))).specializes
        (Set.mem_univ x))) P

/-- Away from the equation's zero locus, every coefficient of its principal cycle is zero.
This uses the actual local unit, so it also excludes unwanted vertical components. -/
theorem affineLine_polynomialUnit_principal_apply_of_notMem
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (P : Polynomial R) (hP : P ≠ 0) (x : Spec (CommRingCat.of (Polynomial R)))
    (hx : P ∉ x.asIdeal) :
    AlgebraicCycle.principal (Spec (CommRingCat.of (Polynomial R)))
      (affineLine_polynomialUnit P hP) x = 0 := by
  let X := Spec (CommRingCat.of (Polynomial R))
  letI : Algebra (Polynomial R) (X.presheaf.stalk x) :=
    (StructureSheaf.toStalk (Polynomial R) x).hom.toAlgebra
  letI : IsLocalization.AtPrime (X.presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (Polynomial R) x
  have hu : IsUnit (((StructureSheaf.toStalk (Polynomial R) x).hom P) :
      X.presheaf.stalk x) :=
    IsLocalization.map_units (M := x.asIdeal.primeCompl) (X.presheaf.stalk x) ⟨P, hx⟩
  change X.ord _ x = 0
  rw [← affineLine_polynomialUnit_val_stalk P hP x]
  by_cases hcodim : Order.coheight x = 1
  · letI : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hcodim.le
    rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hcodim]
    change Multiplicative.toAdd
      ((Ring.ordFrac (X.presheaf.stalk x)
        (algebraMap (X.presheaf.stalk x) X.functionField
          ((StructureSheaf.toStalk (Polynomial R) x).hom P))).unzeroD 1) = 0
    rw [Ring.ordFrac_of_isUnit (R := X.presheaf.stalk x) hu]
    rfl
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hcodim _

/-- At the prime cut out by the equation itself the multiplicity is one: its local
quotient is the residue field and has length one. No normality assumption is needed. -/
theorem affineLine_polynomialUnit_principal_apply_of_span
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (P : Polynomial R) (hP : P ≠ 0) (x : Spec (CommRingCat.of (Polynomial R)))
    (hspan : x.asIdeal = Ideal.span {P}) :
    AlgebraicCycle.principal (Spec (CommRingCat.of (Polynomial R)))
      (affineLine_polynomialUnit P hP) x = 1 := by
  let X := Spec (CommRingCat.of (Polynomial R))
  let a : X.presheaf.stalk x := (StructureSheaf.toStalk (Polynomial R) x).hom P
  letI : Algebra (Polynomial R) (X.presheaf.stalk x) :=
    (StructureSheaf.toStalk (Polynomial R) x).hom.toAlgebra
  letI : IsLocalization.AtPrime (X.presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (Polynomial R) x
  have hPunit : ¬ IsUnit P := by
    intro h
    exact x.isPrime.ne_top (by rw [hspan, Ideal.span_singleton_eq_top.mpr h])
  have hcodim : Order.coheight x = 1 := by
    rw [← idealHeight_eq_coheight (CommRingCat.of (Polynomial R)) x, hspan]
    exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hP) hPunit
  have hmax : Ideal.span {a} = IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal x.asIdeal (X.presheaf.stalk x),
      hspan, Ideal.map_span, Set.image_singleton]
    rfl
  have hlength : Ring.ord (X.presheaf.stalk x) a = 1 := by
    rw [Ring.ord, Module.length_eq_one_iff]
    letI : (Ideal.span {a}).IsMaximal := hmax ▸ inferInstance
    rw [isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective
      (S := (X.presheaf.stalk x) ⧸ Ideal.span {a}) Ideal.Quotient.mk_surjective]
    letI := Ideal.Quotient.field (Ideal.span {a})
    exact instIsSimpleModule _
  have ha : a ≠ 0 := by
    intro h
    have hv := affineLine_polynomialUnit_val_stalk P hP x
    change algebraMap (X.presheaf.stalk x) X.functionField a = _ at hv
    rw [h, map_zero] at hv
    exact (affineLine_polynomialUnit P hP).ne_zero hv.symm
  letI : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hcodim.le
  change X.ord _ x = 1
  rw [← affineLine_polynomialUnit_val_stalk P hP x,
    Scheme.ord_eq_ordHom_of_coheight_eq_one hcodim]
  change Multiplicative.toAdd
    ((Ring.ordFrac (X.presheaf.stalk x)
      (algebraMap (X.presheaf.stalk x) X.functionField a)).unzeroD 1) = 1
  rw [Ring.ordFrac_eq_ord _ ha,
    Ring.ordMonoidWithZeroHom_eq_coe _ (mem_nonZeroDivisors_of_ne_zero ha)
      (n := 1) hlength]
  rfl

open scoped Classical in
/-- A nonzero equation defining a prime closed subscheme of the affine line has principal
cycle equal to its point generator with coefficient one. This includes all coefficients,
not just the coefficient along the given subscheme. -/
theorem affineLine_polynomialUnit_principal_eq_single
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (P : Polynomial R) (hP : P ≠ 0) (x : Spec (CommRingCat.of (Polynomial R)))
    (hspan : x.asIdeal = Ideal.span {P}) :
    AlgebraicCycle.principal (Spec (CommRingCat.of (Polynomial R)))
      (affineLine_polynomialUnit P hP) = Function.locallyFinsuppWithin.single x 1 := by
  classical
  apply Function.locallyFinsuppWithin.ext
  intro y
  by_cases hy : y = x
  · subst y
    rw [affineLine_polynomialUnit_principal_apply_of_span P hP x hspan]
    simp
  · rw [Function.locallyFinsuppWithin.single_apply, if_neg hy]
    by_cases hmem : P ∈ y.asIdeal
    · haveI : (Ideal.span {P}).IsPrime := hspan ▸ x.isPrime
      have hprime : Prime P := (Ideal.span_singleton_prime hP).mp inferInstance
      by_cases hcodim : Order.coheight y = 1
      · have hideal : y.asIdeal = Ideal.span {P} :=
          Ideal.eq_span_singleton_of_height_eq_one
            ((idealHeight_eq_coheight (CommRingCat.of (Polynomial R)) y).trans hcodim)
            hmem hprime
        exact False.elim (hy (PrimeSpectrum.ext (hideal.trans hspan.symm)))
      · change (Spec (CommRingCat.of (Polynomial R))).ord _ y = 0
        exact Scheme.ord_eq_zero_of_coheight_neq_one hcodim _
    · exact affineLine_polynomialUnit_principal_apply_of_notMem P hP y hmem

/-- The prime polynomial divisor is the degree-`k` point generator whenever its point
has degree `k`. The grading function is arbitrary; no dimension-function axiom is needed. -/
theorem affineLine_polynomialUnit_principal_eq_cycleGroup_single
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (P : Polynomial R) (hP : P ≠ 0) (x : Spec (CommRingCat.of (Polynomial R)))
    (hspan : x.asIdeal = Ideal.span {P})
    (d : Spec (CommRingCat.of (Polynomial R)) → ℤ) (k : ℤ) (hx : d x = k) :
    AlgebraicCycle.principal (Spec (CommRingCat.of (Polynomial R)))
      (affineLine_polynomialUnit P hP) =
        toAlgebraicCycle d k (single d k x hx 1) := by
  classical
  exact affineLine_polynomialUnit_principal_eq_single P hP x hspan

/-- A monic prime equation has zero Chow class on the affine line. The cycle is
identified with the intrinsic principal divisor, retaining its scheme-theoretic multiplicity. -/
theorem affineLine_monic_chowClass_eq_zero
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : Spec (CommRingCat.of (Polynomial R)) ⟶ S) [LocallyOfFiniteType p]
    (P : Polynomial R) (hP : P.Monic) (x : Spec (CommRingCat.of (Polynomial R)))
    (hspan : x.asIdeal = Ideal.span {P}) (n : ℤ)
    (hX : p.relativeDimensionFunction δ (genericPoint _) = n)
    (hx : p.relativeDimensionFunction δ x = n - 1) :
    chowClass (p.relativeDimensionFunction δ) (n - 1)
      (single (p.relativeDimensionFunction δ) (n - 1) x hx 1) = 0 := by
  have heq : single (p.relativeDimensionFunction δ) (n - 1) x hx 1 =
      p.principalDivisor δ n hX (affineLine_polynomialUnit P hP.ne_zero) := by
    apply toAlgebraicCycle_injective
    exact (affineLine_polynomialUnit_principal_eq_cycleGroup_single
      P hP.ne_zero x hspan _ _ hx).symm
  rw [heq, chowClass_eq_zero_iff]
  exact RationalEquivalence.principalDivisor_mem_boundaries δ p n hX _

/-- The local numerator/denominator length difference, indexed by the global components
through the point and weighted by their actual generic multiplicities. -/
theorem principal_stalk_length_sub_eq_sum_components
    (X : Scheme.{u}) [IsLocallyNoetherian X] (x : X) (hx : Order.coheight x = 1)
    (a b : X.presheaf.stalk x)
    (ha : IsSMulRegular (X.presheaf.stalk x) a)
    (hb : IsSMulRegular (X.presheaf.stalk x) b) :
    ((Ring.ord (X.presheaf.stalk x) a).toNat : ℤ) -
        ((Ring.ord (X.presheaf.stalk x) b).toNat : ℤ) =
      ∑ᶠ C : {C : irreducibleComponents X // x ∈ (C : Set X)},
        (let p := (Scheme.PointClosure.stalkMinimalPrimesEquivComponents x).symm C
         ((Module.length (X.presheaf.stalk x)
             ((X.presheaf.stalk x) ⧸ (p.1 ⊔ Ideal.span {a}))).toNat : ℤ) -
           ((Module.length (X.presheaf.stalk x)
             ((X.presheaf.stalk x) ⧸ (p.1 ⊔ Ideal.span {b}))).toNat : ℤ)) *
        (AlgebraicCycle.genericMultiplicity X (genericPoints.ofComponent C.1) : ℤ) := by
  classical
  let R := X.presheaf.stalk x
  letI : Fintype (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).fintype
  let e := (Fintype.equivFin (minimalPrimes R)).symm
  let q : Fin (Fintype.card (minimalPrimes R)) → PrimeSpectrum R :=
    fun i ↦ ⟨(e i).1, (e i).2.isPrime⟩
  have hqinj : Function.Injective q := by
    intro i j hij
    apply e.injective
    exact Subtype.ext (congrArg PrimeSpectrum.asIdeal hij)
  have hsupp : Module.support R R = Set.univ := by
    rw [Module.support_eq_zeroLocus, Module.annihilator_eq_bot.mpr
      ((faithfulSMul_iff_algebraMap_injective R R).mpr fun {_ _} h ↦ h)]
    simp
  have hmin (p : PrimeSpectrum R) :
      Minimal (· ∈ Module.support R R) p ↔ p.asIdeal ∈ minimalPrimes R := by
    simp only [hsupp, Set.mem_univ, minimal_true]
    exact PrimeSpectrum.isMin_iff
  have hcomplete (p : PrimeSpectrum R) (hp : Minimal (· ∈ Module.support R R) p) :
      ∃ i, q i = p := by
    refine ⟨e.symm ⟨p.asIdeal, (hmin p).mp hp⟩, ?_⟩
    apply PrimeSpectrum.ext
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hdim : Module.supportDim R R = 1 := by
    rw [Module.supportDim_self_eq_ringKrullDim]
    change ringKrullDim (X.presheaf.stalk x) = 1
    rw [ringKrullDim_stalk_eq_coheight, hx]
    rfl
  have hquot (c : R) :
      Module.length R (QuotSMulTop c R) = Ring.ord R c := by
    have he : c • (⊤ : Submodule R R) = Ideal.span {c} := by
      ext r
      simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
        Ideal.mem_span_singleton, smul_eq_mul]
      exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩, fun ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩⟩
    exact (Submodule.quotEquivOfEq _ _ he).length_eq
  have h := Module.length_quotSMulTop_sub_eq_sum_minimalPrimes_of_regular R a b ha hb
    hdim q hqinj (fun i ↦ (hmin _).mpr (e i).2) hcomplete
  rw [hquot a, hquot b] at h
  rw [h]
  rw [← finsum_eq_sum_of_fintype]
  let E := e.trans (Scheme.PointClosure.stalkMinimalPrimesEquivComponents x)
  apply finsum_eq_of_bijective E E.bijective
  intro i
  have hweight := AlgebraicCycle.genericMultiplicity_component_eq_length_stalk_atPrime X x (e i)
  letI : (e i).1.IsPrime := (e i).2.isPrime
  have hw := congrArg ENat.toNat hweight
  simp only [ENat.toNat_coe] at hw
  dsimp [E]
  rw [Equiv.symm_apply_apply]
  change _ * _ = _ * _
  congr 1
  exact_mod_cast hw.symm

/-- Flat base change, numerator and denominator separately, followed by the actual
minimal-prime/component correspondence. The source may be nonreduced or reducible. -/
theorem principal_flat_length_sub_eq_sum_components
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsIntegral Y]
    (f : X ⟶ Y) [Flat f] (x : X) (hx : Order.coheight x = 1)
    (a b : Y.presheaf.stalk (f x)) (ha : a ≠ 0) (hb : b ≠ 0) :
    (((Ring.ord (Y.presheaf.stalk (f x)) a).toNat : ℤ) -
        ((Ring.ord (Y.presheaf.stalk (f x)) b).toNat : ℤ)) *
        ((Module.length (X.presheaf.stalk x) (f.sourceStalkQuotient x)).toNat : ℤ) =
      ∑ᶠ C : {C : irreducibleComponents X // x ∈ (C : Set X)},
        (let p := (Scheme.PointClosure.stalkMinimalPrimesEquivComponents x).symm C
         ((Module.length (X.presheaf.stalk x)
             ((X.presheaf.stalk x) ⧸ (p.1 ⊔ Ideal.span {((f.stalkMap x).hom a)}))).toNat : ℤ) -
           ((Module.length (X.presheaf.stalk x)
             ((X.presheaf.stalk x) ⧸ (p.1 ⊔ Ideal.span {((f.stalkMap x).hom b)}))).toNat : ℤ)) *
        (AlgebraicCycle.genericMultiplicity X (genericPoints.ofComponent C.1) : ℤ) := by
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  letI : Algebra A B := (f.stalkMap x).hom.toAlgebra
  letI : IsLocalHom (algebraMap A B) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  letI : Module.Flat A B := Flat.stalkMap f x
  have haA : IsSMulRegular A a := fun _ _ h ↦ mul_left_cancel₀ ha h
  have hbA : IsSMulRegular A b := fun _ _ h ↦ mul_left_cancel₀ hb h
  have h := principal_stalk_length_sub_eq_sum_components X x hx
    ((f.stalkMap x).hom a) ((f.stalkMap x).hom b) haA.of_flat hbA.of_flat
  have hlen (c : A) :
      ((Ring.ord B ((f.stalkMap x).hom c)).toNat : ℤ) =
        ((Ring.ord A c).toNat : ℤ) *
          ((Module.length B (f.sourceStalkQuotient x)).toNat : ℤ) := by
    change ((Ring.ord B (algebraMap A B c)).toNat : ℤ) = _
    rw [Ring.ord_algebraMap_of_flatLocal, ENat.toNat_mul, Nat.cast_mul]
    rfl
  rw [hlen a, hlen b, ← sub_mul] at h
  exact h


/-- The closed immersion of a reduced component pushes a principal coefficient forward
with residue degree one. -/
theorem principal_component_apply
    (X : Scheme.{u}) [IsLocallyNoetherian X] (d : X → ℤ) [IsDimensionFunction d]
    (k : ℤ) (C : irreducibleComponents X)
    (hC : d (genericPoints.ofComponent C).1 = k + 1)
    (g : (Scheme.PointClosure.scheme (genericPoints.ofComponent C).1).functionFieldˣ)
    (c : Scheme.PointClosure.scheme (genericPoints.ofComponent C).1) :
    toAlgebraicCycle d k
      (RationalEquivalence.principal d k (genericPoints.ofComponent C).1 hC g)
        ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1) c) =
      (Scheme.PointClosure.scheme (genericPoints.ofComponent C).1).ord g c := by
  classical
  let i := Scheme.PointClosure.ι (genericPoints.ofComponent C).1
  have hpre : i.base ⁻¹' {i c} = {c} := by
    ext z
    exact i.isEmbedding.injective.eq_iff
  have hdegree : i.residueDegree c = 1 := by
    letI : IsIso (i.residueFieldMap c) :=
      Scheme.PointClosure.iota_residueFieldMap_isIso _ c
    unfold Scheme.Hom.residueDegree
    exact Module.finrank_of_bijective_algebraMap
      (ConcreteCategory.bijective_of_isIso (i.residueFieldMap c))
  change (∑ᶠ z ∈ i.base ⁻¹' {i c},
    (Scheme.PointClosure.scheme (genericPoints.ofComponent C).1).ord g z *
      (AlgebraicCycle.mapCoeff i (fun z ↦ d (i z)) d z : ℤ)) = _
  rw [hpre, finsum_mem_singleton]
  simp [AlgebraicCycle.mapCoeff, hdegree]

section

attribute [local instance] specializationOrder

/-- An ambient codimension-one point distinct from the component generic point has
codimension one on the reduced component. -/
theorem principal_component_coheight_one
    (X : Scheme.{u}) (C : irreducibleComponents X)
    (c : Scheme.PointClosure.scheme (genericPoints.ofComponent C).1)
    (hx : Order.coheight ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1) c) = 1)
    (hne : (Scheme.PointClosure.ι (genericPoints.ofComponent C).1) c ≠
      (genericPoints.ofComponent C).1) : Order.coheight c = 1 := by
  let i := Scheme.PointClosure.ι (genericPoints.ofComponent C).1
  have hi : StrictMono (fun z ↦ i z) := by
    intro a b hab
    exact lt_of_le_of_ne ((show b ⤳ a from hab.le).map i.continuous)
      (fun he ↦ hab.ne (i.isEmbedding.injective he))
  have hle : Order.coheight c ≤ 1 :=
    (Order.coheight_le_coheight_apply_of_strictMono (fun z ↦ i z) hi c).trans hx.le
  obtain hz | hone := Order.le_one_iff.mp hle
  · have hgen := (genericPoint_spec (Scheme.PointClosure.scheme
      (genericPoints.ofComponent C).1)).specializes (Set.mem_univ c)
    have hspec := (Order.coheight_eq_zero.mp hz) hgen
    have he : c = genericPoint (Scheme.PointClosure.scheme (genericPoints.ofComponent C).1) :=
      ((show c ⤳ genericPoint (Scheme.PointClosure.scheme
        (genericPoints.ofComponent C).1) from hspec).antisymm hgen).eq
    apply False.elim
    apply hne
    rw [he]
    exact Scheme.PointClosure.ι_map_genericPoint _
  · exact hone

end

/-- A principal cycle on a reduced irreducible component has zero coefficients outside
that component. This follows directly from the coefficient formula for pushforward. -/
theorem principal_component_support_subset
    (X : Scheme.{u}) [IsLocallyNoetherian X] (d : X → ℤ) [IsDimensionFunction d]
    (k : ℤ) (C : irreducibleComponents X)
    (hC : d (genericPoints.ofComponent C).1 = k + 1)
    (g : (Scheme.PointClosure.scheme (genericPoints.ofComponent C).1).functionFieldˣ) :
    (toAlgebraicCycle d k
      (RationalEquivalence.principal d k (genericPoints.ofComponent C).1 hC g)).support ⊆
        (C : Set X) := by
  intro x hx
  change (∑ᶠ y ∈ (Scheme.PointClosure.ι (genericPoints.ofComponent C).1).base ⁻¹' {x},
    _ * (AlgebraicCycle.mapCoeff _ _ _ y : ℤ)) ≠ 0 at hx
  obtain ⟨y, hy, _⟩ := exists_ne_zero_of_finsum_mem_ne_zero hx
  have hm : x ∈ Set.range (Scheme.PointClosure.ι (genericPoints.ofComponent C).1) :=
    ⟨y, hy⟩
  rw [Scheme.PointClosure.range_ι, genericPoints.isGenericPoint_ofComponent C] at hm
  exact hm

/-- Components not containing the point contribute zero to the component principal sum. -/
theorem principal_component_apply_eq_zero_of_notMem
    (X : Scheme.{u}) [IsLocallyNoetherian X] (d : X → ℤ) [IsDimensionFunction d]
    (k : ℤ) (C : irreducibleComponents X)
    (hC : d (genericPoints.ofComponent C).1 = k + 1)
    (g : (Scheme.PointClosure.scheme (genericPoints.ofComponent C).1).functionFieldˣ)
    (x : X) (hx : x ∉ (C : Set X)) :
    toAlgebraicCycle d k
      (RationalEquivalence.principal d k (genericPoints.ofComponent C).1 hC g) x = 0 := by
  by_contra h
  exact hx (principal_component_support_subset X d k C hC g h)

/-- Over the target's generic point, the function on every reduced component is a
local unit, so its pushed-forward principal coefficient vanishes. -/
theorem principal_component_apply_eq_zero_of_image_genericPoint
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsIntegral Y]
    (f : X ⟶ Y) [Flat f] (d : X → ℤ) [IsDimensionFunction d]
    (k : ℤ) (C : irreducibleComponents X)
    (hC : d (genericPoints.ofComponent C).1 = k + 1)
    (g : Y.functionFieldˣ) (x : X) (hx : f x = genericPoint Y) :
    toAlgebraicCycle d k
      (RationalEquivalence.principal d k (genericPoints.ofComponent C).1 hC
        ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1 ≫ f).functionFieldUnitsMap
          (Scheme.Hom.flatComponent_mapsGenericPoint f (genericPoints.ofComponent C)) g)) x = 0 := by
  change (∑ᶠ c ∈ (Scheme.PointClosure.ι (genericPoints.ofComponent C).1).base ⁻¹' {x},
    _ * (AlgebraicCycle.mapCoeff _ _ _ c : ℤ)) = 0
  apply finsum_mem_eq_zero_of_forall_eq_zero
  intro c hc
  have hfc : (Scheme.PointClosure.ι (genericPoints.ofComponent C).1 ≫ f) c = genericPoint Y := by
    change f ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1) c) = _
    exact (congrArg f hc).trans hx
  rw [AlgebraicCycle.principal_apply,
    AlgebraicCycle.principal_ord_pullback_of_image_genericPoint
      (Scheme.PointClosure.ι (genericPoints.ofComponent C).1 ≫ f)
      (Scheme.Hom.flatComponent_mapsGenericPoint f (genericPoints.ofComponent C)) g c hfc,
    zero_mul]


/-- Component principal coefficients are the intrinsic local quotient lengths for the
actual minimal stalk prime. No flatness of the component-to-target map is assumed. -/
theorem principal_component_pullback_apply_eq_length_sub_of_div
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsIntegral Y]
    (f : X ⟶ Y) [Flat f] (d : X → ℤ) [IsDimensionFunction d]
    (k : ℤ) (C : irreducibleComponents X)
    (hC : d (genericPoints.ofComponent C).1 = k + 1)
    (g : Y.functionFieldˣ)
    (c : Scheme.PointClosure.scheme (genericPoints.ofComponent C).1)
    (hx : Order.coheight ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1) c) = 1)
    (hd : d ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1) c) = k)
    (a b : Y.presheaf.stalk (f ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1) c)))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hg : algebraMap _ Y.functionField a / algebraMap _ Y.functionField b = g) :
    toAlgebraicCycle d k
      (RationalEquivalence.principal d k (genericPoints.ofComponent C).1 hC
        ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1 ≫ f).functionFieldUnitsMap
          (Scheme.Hom.flatComponent_mapsGenericPoint f (genericPoints.ofComponent C)) g))
        ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1) c) =
      let x := (Scheme.PointClosure.ι (genericPoints.ofComponent C).1) c
      let p := (Scheme.PointClosure.stalkMinimalPrimesEquivComponents x).symm
        ⟨C, by
          rw [← genericPoints.isGenericPoint_ofComponent C, ← Scheme.PointClosure.range_ι]
          exact ⟨c, rfl⟩⟩
      ((Module.length (X.presheaf.stalk x)
        ((X.presheaf.stalk x) ⧸ (p.1 ⊔ Ideal.span {((f.stalkMap x).hom a)}))).toNat : ℤ) -
      ((Module.length (X.presheaf.stalk x)
        ((X.presheaf.stalk x) ⧸ (p.1 ⊔ Ideal.span {((f.stalkMap x).hom b)}))).toNat : ℤ) := by
  let i := Scheme.PointClosure.ι (genericPoints.ofComponent C).1
  have hmem : i c ∈ (C : Set X) := by
    rw [← genericPoints.isGenericPoint_ofComponent C, ← Scheme.PointClosure.range_ι]
    exact ⟨c, rfl⟩
  have hne : i c ≠ (genericPoints.ofComponent C).1 := by
    intro he
    have hh := congrArg d he
    rw [hd, hC] at hh
    omega
  have hc := principal_component_coheight_one X C c hx hne
  rw [principal_component_apply,
    AlgebraicCycle.principal_ord_pullback_eq_length_sub_of_div
      (i ≫ f) (Scheme.Hom.flatComponent_mapsGenericPoint f (genericPoints.ofComponent C))
      g c hc a b ha hb hg]
  have hspan (a : Y.presheaf.stalk (f (i c))) :
      Ring.ord ((Scheme.PointClosure.scheme (genericPoints.ofComponent C).1).presheaf.stalk c)
        (((i ≫ f).stalkMap c).hom a) =
      Module.length (X.presheaf.stalk (i c))
        ((X.presheaf.stalk (i c)) ⧸
          (((Scheme.PointClosure.stalkMinimalPrimesEquivComponents (i c)).symm ⟨C, hmem⟩).1 ⊔
            Ideal.span {((f.stalkMap (i c)).hom a)})) := by
    unfold Ring.ord
    rw [Scheme.Hom.stalkMap_comp]
    exact Scheme.PointClosure.component_stalkQuotientSpan_length_eq C c hmem
      ((f.stalkMap (i c)).hom a)
  rw [hspan a, hspan b]

/-- The component-weighted coefficient in the codimension-one image branch. -/
theorem principal_flat_ord_mul_length_eq_sum_components
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsIntegral Y]
    (f : X ⟶ Y) [Flat f] (d : X → ℤ) [IsDimensionFunction d]
    (k : ℤ) (hC : ∀ C : irreducibleComponents X, d (genericPoints.ofComponent C).1 = k + 1)
    (g : Y.functionFieldˣ) (x : X) (hx : Order.coheight x = 1) (hd : d x = k)
    (hy : Order.coheight (f x) = 1) :
    Y.ord g (f x) *
        ((Module.length (X.presheaf.stalk x) (f.sourceStalkQuotient x)).toNat : ℤ) =
      ∑ᶠ C : irreducibleComponents X,
        toAlgebraicCycle d k
          ((AlgebraicCycle.genericMultiplicity X (genericPoints.ofComponent C) : ℤ) •
            RationalEquivalence.principal d k (genericPoints.ofComponent C).1 (hC C)
              ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1 ≫ f).functionFieldUnitsMap
                (Scheme.Hom.flatComponent_mapsGenericPoint f (genericPoints.ofComponent C)) g)) x := by
  classical
  let A := Y.presheaf.stalk (f x)
  obtain ⟨a, b, hb, hg⟩ := IsFractionRing.div_surjective A (g : Y.functionField)
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, map_zero, zero_div] at hg
    exact g.ne_zero hg.symm
  let term : irreducibleComponents X → ℤ := fun C ↦
    toAlgebraicCycle d k
      ((AlgebraicCycle.genericMultiplicity X (genericPoints.ofComponent C) : ℤ) •
        RationalEquivalence.principal d k (genericPoints.ofComponent C).1 (hC C)
          ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1 ≫ f).functionFieldUnitsMap
            (Scheme.Hom.flatComponent_mapsGenericPoint f (genericPoints.ofComponent C)) g)) x
  have hrestrict : (∑ᶠ C : {C : irreducibleComponents X // x ∈ (C : Set X)}, term C.1) =
      ∑ᶠ C : irreducibleComponents X, term C := by
    rw [finsum_subtype_eq_finsum_cond]
    change (∑ᶠ C ∈ {C : irreducibleComponents X | x ∈ (C : Set X)}, term C) = _
    rw [← finsum_mem_univ term]
    apply finsum_mem_inter_support_eq'
    intro C hnonzero
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    by_contra hnot
    apply hnonzero
    change (_ : ℤ) •
      (toAlgebraicCycle d k
        (RationalEquivalence.principal d k (genericPoints.ofComponent C).1 (hC C)
          ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1 ≫ f).functionFieldUnitsMap
            (Scheme.Hom.flatComponent_mapsGenericPoint f (genericPoints.ofComponent C)) g)) x) = 0
    rw [principal_component_apply_eq_zero_of_notMem X d k C (hC C) _ x hnot, smul_zero]
  rw [AlgebraicCycle.principal_ord_eq_length_sub_of_div g (f x) hy a b ha0 hb0 hg,
    principal_flat_length_sub_eq_sum_components f x hx a b ha0 hb0]
  change _ = ∑ᶠ C, term C
  rw [← hrestrict]
  apply finsum_congr
  rintro ⟨C, hCx⟩
  have hm : x ∈ Set.range (Scheme.PointClosure.ι (genericPoints.ofComponent C).1) := by
    rw [Scheme.PointClosure.range_ι, genericPoints.isGenericPoint_ofComponent C]
    exact hCx
  obtain ⟨c, rfl⟩ := hm
  have hp := principal_component_pullback_apply_eq_length_sub_of_div
    f d k C (hC C) g c hx hd a b ha0 hb0 hg
  change _ * _ = (_ : ℤ) •
    (toAlgebraicCycle d k
      (RationalEquivalence.principal d k (genericPoints.ofComponent C).1 (hC C)
        ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1 ≫ f).functionFieldUnitsMap
          (Scheme.Hom.flatComponent_mapsGenericPoint f (genericPoints.ofComponent C)) g)) _)
  rw [hp, smul_eq_mul, mul_comm]

private theorem principal_components_locallyFinite
    (X : Scheme.{u}) [IsLocallyNoetherian X] :
    LocallyFinite fun C : irreducibleComponents X ↦ (C : Set X) := by
  intro x
  obtain ⟨U, hU, hxU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  refine ⟨U, U.2.mem_nhds hxU, ?_⟩
  letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  letI : NoetherianSpace U := noetherianSpace_of_isAffineOpen U hU
  letI : Finite (irreducibleComponents U) := NoetherianSpace.finite_irreducibleComponents
  let J := {C : irreducibleComponents X // ((C : Set X) ∩ U).Nonempty}
  let componentMap : J → irreducibleComponents U := fun C ↦
    ⟨Subtype.val ⁻¹' (C.1 : Set X),
      preimage_mem_irreducibleComponents C.1.2 U.2.isOpenEmbedding_subtypeVal
        (by
          obtain ⟨y, hyC, hyU⟩ := C.2
          exact ⟨y, hyC, ⟨⟨y, hyU⟩, rfl⟩⟩)⟩
  have recover (C : J) :
      closure (Subtype.val '' (componentMap C : Set U)) = (C.1 : Set X) := by
    apply closure_image_preimage_of_isPreirreducible Subtype.val
      U.2.isOpenEmbedding_subtypeVal.isOpenMap (C.1 : Set X)
    · obtain ⟨y, hyC, hyU⟩ := C.2
      exact ⟨⟨y, hyU⟩, hyC⟩
    · exact C.1.2.1.2
    · exact isClosed_of_mem_irreducibleComponents _ C.1.2
  haveI : Finite J := Finite.of_injective componentMap fun C D h ↦ by
    apply Subtype.ext
    apply Subtype.ext
    rw [← recover C, h, recover D]
  exact (Set.finite_coe_iff).mp (show Finite J from inferInstance)

/-- The multiplicity-weighted principal cycles on the reduced irreducible components of a
flat source form a locally finite family. -/
theorem principalComponents_locallyFinite
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [IsIntegral Y.left] (k : ℤ)
    (hY : Y.hom.relativeDimensionFunction δ (genericPoint Y.left) = k)
    (f : X ⟶ Y) (r : ℕ) [Flat f.left] [Scheme.Hom.RelativeDimension f.left r]
    (g : Y.left.functionFieldˣ) :
    LocallyFinite fun C : irreducibleComponents X.left ↦
      let η : genericPoints X.left := genericPoints.ofComponent C
      (toAlgebraicCycle (X.hom.relativeDimensionFunction δ) ((k - 1) + (r : ℤ))
        ((@AlgebraicCycle.genericMultiplicity X.left
            (LocallyOfFiniteType.isLocallyNoetherian X.hom)
            η : ℤ) •
          @RationalEquivalence.principal X.left
            (LocallyOfFiniteType.isLocallyNoetherian X.hom)
            (X.hom.relativeDimensionFunction δ) inferInstance ((k - 1) + (r : ℤ))
            η.1
            (Scheme.Hom.flatComponent_dimension δ X Y k hY f r η)
            ((Scheme.PointClosure.ι η.1 ≫ f.left).functionFieldUnitsMap
              (Scheme.Hom.flatComponent_mapsGenericPoint f.left η) g))).support := by
  letI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  apply (principal_components_locallyFinite X.left).subset
  intro C x hx
  have hnonzero :
      toAlgebraicCycle (X.hom.relativeDimensionFunction δ) ((k - 1) + (r : ℤ))
        (RationalEquivalence.principal (X.hom.relativeDimensionFunction δ)
          ((k - 1) + (r : ℤ)) (genericPoints.ofComponent C).1
          (Scheme.Hom.flatComponent_dimension δ X Y k hY f r (genericPoints.ofComponent C))
          ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1 ≫ f.left).functionFieldUnitsMap
            (Scheme.Hom.flatComponent_mapsGenericPoint f.left (genericPoints.ofComponent C)) g)) x
        ≠ 0 := by
    intro hzero
    apply hx
    change (_ : ℤ) •
      (toAlgebraicCycle (X.hom.relativeDimensionFunction δ) ((k - 1) + (r : ℤ))
        (RationalEquivalence.principal (X.hom.relativeDimensionFunction δ)
          ((k - 1) + (r : ℤ)) (genericPoints.ofComponent C).1
          (Scheme.Hom.flatComponent_dimension δ X Y k hY f r (genericPoints.ofComponent C))
          ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1 ≫ f.left).functionFieldUnitsMap
            (Scheme.Hom.flatComponent_mapsGenericPoint f.left (genericPoints.ofComponent C)) g)) x) = 0
    rw [hzero, smul_zero]
  have hm := principal_component_support_subset X.left
    (X.hom.relativeDimensionFunction δ) ((k - 1) + (r : ℤ)) C
    (Scheme.Hom.flatComponent_dimension δ X Y k hY f r (genericPoints.ofComponent C))
    ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1 ≫ f.left).functionFieldUnitsMap
      (Scheme.Hom.flatComponent_mapsGenericPoint f.left (genericPoints.ofComponent C)) g)
    hnonzero
  exact hm

/-- The pointwise component-weighted coefficient formula for an arbitrary flat source.
The proof compares numerator and denominator lengths on every component through the point;
components not containing the point, generic images, and wrong degrees contribute zero. -/
theorem flatPullback_principal_apply_components
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [IsIntegral Y.left] (k : ℤ)
    (hY : Y.hom.relativeDimensionFunction δ (genericPoint Y.left) = k)
    (f : X ⟶ Y) (r : ℕ) [Flat f.left] [Scheme.Hom.RelativeDimension f.left r]
    (g : Y.left.functionFieldˣ) (x : X.left) :
    toAlgebraicCycle (X.hom.relativeDimensionFunction δ) ((k - 1) + (r : ℤ))
        (flatPullback δ X Y f r (k - 1)
          (Y.hom.principalDivisor δ k hY g)) x =
      ∑ᶠ C : irreducibleComponents X.left,
        toAlgebraicCycle (X.hom.relativeDimensionFunction δ) ((k - 1) + (r : ℤ))
          (let η : genericPoints X.left := genericPoints.ofComponent C
           (@AlgebraicCycle.genericMultiplicity X.left
               (LocallyOfFiniteType.isLocallyNoetherian X.hom) η : ℤ) •
             @RationalEquivalence.principal X.left
               (LocallyOfFiniteType.isLocallyNoetherian X.hom)
               (X.hom.relativeDimensionFunction δ) inferInstance ((k - 1) + (r : ℤ))
               η.1
               (Scheme.Hom.flatComponent_dimension δ X Y k hY f r η)
               ((Scheme.PointClosure.ι η.1 ≫ f.left).functionFieldUnitsMap
                 (Scheme.Hom.flatComponent_mapsGenericPoint f.left η) g)) x := by
  classical
  letI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  letI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  letI := specializationOrder Y.left
  let d := X.hom.relativeDimensionFunction δ
  let K := (k - 1) + (r : ℤ)
  have hgeneric (η : genericPoints X.left) : d η.1 = K + 1 :=
    Scheme.Hom.flatComponent_dimension δ X Y k hY f r η
  by_cases hd : d x = K
  · have hx : Order.coheight x = 1 :=
      AlgebraicCycle.principal_coheight_eq_one_of_generic_dimension
        X.left d (K + 1) hgeneric x (by omega)
    change AlgebraicCycle.flatPullback δ X Y f r K (AlgebraicCycle.principal Y.left g) x = _
    rw [AlgebraicCycle.flatPullback_principal_apply_eq_ord_mul_length
      δ X Y f r K g x hx hd]
    rcases AlgebraicCycle.principal_flat_image_genericPoint_or_coheight_one f.left x hx with hy | hy
    · have hmax : IsMax (genericPoint Y.left) :=
        fun z _ ↦ (genericPoint_spec Y.left).specializes (Set.mem_univ z)
      have hyne : Order.coheight (f.left x) ≠ 1 := by
        rw [hy, Order.coheight_eq_zero.mpr hmax]
        exact zero_ne_one
      rw [Y.left.ord_eq_zero_of_coheight_neq_one hyne g, zero_mul]
      symm
      apply finsum_eq_zero_of_forall_eq_zero
      intro C
      change (_ : ℤ) •
        (toAlgebraicCycle d K
          (RationalEquivalence.principal d K (genericPoints.ofComponent C).1
            (hgeneric (genericPoints.ofComponent C))
            ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1 ≫ f.left).functionFieldUnitsMap
              (Scheme.Hom.flatComponent_mapsGenericPoint f.left (genericPoints.ofComponent C)) g)) x)
        = 0
      rw [principal_component_apply_eq_zero_of_image_genericPoint
        f.left d K C (hgeneric (genericPoints.ofComponent C)) g x hy, smul_zero]
    · exact principal_flat_ord_mul_length_eq_sum_components f.left d K
        (fun C ↦ hgeneric (genericPoints.ofComponent C)) g x hx hd hy
  · have hzero := apply_eq_zero_of_dimension_ne d K
      (flatPullback δ X Y f r (k - 1) (Y.hom.principalDivisor δ k hY g)) hd
    change toAlgebraicCycle d K
      (flatPullback δ X Y f r (k - 1) (Y.hom.principalDivisor δ k hY g)) x = _
    rw [show toAlgebraicCycle d K
      (flatPullback δ X Y f r (k - 1) (Y.hom.principalDivisor δ k hY g)) x = 0 from hzero]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro C
    exact apply_eq_zero_of_dimension_ne d K
      ((AlgebraicCycle.genericMultiplicity X.left (genericPoints.ofComponent C) : ℤ) •
        RationalEquivalence.principal d K (genericPoints.ofComponent C).1
          (hgeneric (genericPoints.ofComponent C))
          ((Scheme.PointClosure.ι (genericPoints.ofComponent C).1 ≫ f.left).functionFieldUnitsMap
            (Scheme.Hom.flatComponent_mapsGenericPoint f.left (genericPoints.ofComponent C)) g)) hd

/-- The flat pullback of a principal divisor on an integral target is the locally finite sum
of the induced principal divisors on the irreducible components of the source, weighted by
their generic multiplicities. -/
theorem flatPullback_principal_eq_sum_components
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [IsIntegral Y.left] (k : ℤ)
    (hY : Y.hom.relativeDimensionFunction δ (genericPoint Y.left) = k)
    (f : X ⟶ Y) (r : ℕ) [Flat f.left] [Scheme.Hom.RelativeDimension f.left r]
    (g : Y.left.functionFieldˣ) :
    flatPullback δ X Y f r (k - 1) (Y.hom.principalDivisor δ k hY g) =
      locallyFiniteSum (X.hom.relativeDimensionFunction δ) ((k - 1) + (r : ℤ))
        (fun C : irreducibleComponents X.left ↦
          let η : genericPoints X.left := genericPoints.ofComponent C
          (@AlgebraicCycle.genericMultiplicity X.left
              (LocallyOfFiniteType.isLocallyNoetherian X.hom)
              η : ℤ) •
            @RationalEquivalence.principal X.left
              (LocallyOfFiniteType.isLocallyNoetherian X.hom)
              (X.hom.relativeDimensionFunction δ) inferInstance ((k - 1) + (r : ℤ))
              η.1
              (Scheme.Hom.flatComponent_dimension δ X Y k hY f r η)
              ((Scheme.PointClosure.ι η.1 ≫ f.left).functionFieldUnitsMap
                (Scheme.Hom.flatComponent_mapsGenericPoint f.left η) g))
        (principalComponents_locallyFinite δ X Y k hY f r g) := by
  apply toAlgebraicCycle_injective
  apply Function.locallyFinsuppWithin.ext
  intro x
  rw [locallyFiniteSum_apply]
  exact flatPullback_principal_apply_components δ X Y k hY f r g x

/-- The component sum formula yields an actual boundary using the locally finite
component closures, not merely the supports of its summands. -/
theorem flatPullback_principal_mem_boundaries
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [IsIntegral Y.left] (k : ℤ)
    (hY : Y.hom.relativeDimensionFunction δ (genericPoint Y.left) = k)
    (f : X ⟶ Y) (r : ℕ) [Flat f.left] [Scheme.Hom.RelativeDimension f.left r]
    (g : Y.left.functionFieldˣ) :
    flatPullback δ X Y f r (k - 1) (Y.hom.principalDivisor δ k hY g) ∈
      @RationalEquivalence.boundaries X.left
        (LocallyOfFiniteType.isLocallyNoetherian X.hom)
        (X.hom.relativeDimensionFunction δ) inferInstance ((k - 1) + (r : ℤ)) := by
  letI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  rw [flatPullback_principal_eq_sum_components δ X Y k hY f r g]
  apply RationalEquivalence.weighted_principal_sum_mem_boundaries
  have he : (fun C : irreducibleComponents X.left ↦
      (Scheme.PointClosure.closedSubset (genericPoints.ofComponent C).1 : Set X.left)) =
      (fun C : irreducibleComponents X.left ↦ (C : Set X.left)) := by
    funext C
    exact genericPoints.isGenericPoint_ofComponent C
  rw [he]
  exact principal_components_locallyFinite X.left


end AlgebraicGeometry.CycleGroup
