module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.RingTheory.Ideal.Principal

import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Tactic.CrossRefAttribute

/-!
# Beauville-Laszlo glueing pairs

This file owns the two maps in the Beauville-Laszlo Cech sequence, the comparison on power
torsion, and the glueing-pair predicate.  The exactness criteria identify the three terms of the
Cech sequence with the injective and surjective parts of the torsion comparison.

@stack 0BNR
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

variable {R R' : Type u} [CommRing R] [CommRing R']

/-- The image of an `f`-power-torsion element under a ring homomorphism is again
`f`-power torsion. -/
@[stacks 0BNR "power torsion is preserved by scalar extension"]
theorem algebraMap_mem_fPowerTorsion
    (φ : R →+* R') (f : R)
    (x : Submodule.torsion' R R (Submonoid.powers f)) :
    let _ : Algebra R R' := φ.toAlgebra
    (Algebra.linearMap R R') (x : R) ∈
      Submodule.torsion' R R' (Submonoid.powers f) := by
  letI : Algebra R R' := φ.toAlgebra
  rcases x.property with ⟨a, ha⟩
  change a.val • (x : R) = 0 at ha
  refine ⟨a, ?_⟩
  change a.val • (Algebra.linearMap R R') (x : R) = 0
  rw [← map_smul, ha, map_zero]

/-- The canonical map on `f`-power torsion induced by `φ : R →+* R'`. -/
@[stacks 0BNR "the map on power torsion"]
noncomputable def fPowerTorsionToExtension
    (φ : R →+* R') (f : R) :
    let _ : Algebra R R' := φ.toAlgebra
    Submodule.torsion' R R (Submonoid.powers f) →ₗ[R]
      Submodule.torsion' R R' (Submonoid.powers f) :=
  let _ : Algebra R R' := φ.toAlgebra
  ((Algebra.linearMap R R').domRestrict
      (Submodule.torsion' R R (Submonoid.powers f))).codRestrict
    (Submodule.torsion' R R' (Submonoid.powers f))
    (algebraMap_mem_fPowerTorsion φ f)

/-- The left map `R → R' × R_f` in the Beauville-Laszlo Cech sequence. -/
@[stacks 0BNR "the left map in the Cech sequence"]
abbrev beauvilleLaszloCechLeftMap
    (φ : R →+* R') (f : R) :
    let _ : Algebra R R' := φ.toAlgebra
    R →ₗ[R] R' × Localization.Away f :=
  let _ : Algebra R R' := φ.toAlgebra
  LinearMap.prod
    (Algebra.linearMap R R')
    (Algebra.linearMap R (Localization.Away f))

/-- The right map `R' × R_f → R'_f` in the Beauville-Laszlo Cech sequence. -/
@[stacks 0BNR "the right map in the Cech sequence"]
abbrev beauvilleLaszloCechRightMap
    (φ : R →+* R') (f : R) :
    let _ : Algebra R R' := φ.toAlgebra
    R' × Localization.Away f →ₗ[R] Localization.Away (algebraMap R R' f) :=
  let _ : Algebra R R' := φ.toAlgebra
  let left : R' × Localization.Away f →ₗ[R] Localization.Away (algebraMap R R' f) :=
    ((Algebra.linearMap R' (Localization.Away (algebraMap R R' f))).restrictScalars R).comp
      (LinearMap.fst R R' (Localization.Away f))
  let right : R' × Localization.Away f →ₗ[R] Localization.Away (algebraMap R R' f) :=
    ((Localization.awayMapₐ (Algebra.ofId R R') f).toLinearMap).comp
      (LinearMap.snd R R' (Localization.Away f))
  left - right

/-- The two maps in the Beauville-Laszlo Cech sequence compose to zero. -/
@[stacks 0BNR, stacks 0BNQ "the Cech maps form a complex"]
theorem beauvilleLaszloCech_comp_eq_zero
    (φ : R →+* R') (f : R) :
    let _ : Algebra R R' := φ.toAlgebra
    (beauvilleLaszloCechRightMap φ f).comp (beauvilleLaszloCechLeftMap φ f) =
      (0 : R →ₗ[R] Localization.Away (algebraMap R R' f)) := by
  letI : Algebra R R' := φ.toAlgebra
  apply LinearMap.ext
  intro x
  change algebraMap R' _ (algebraMap R R' x) -
    Localization.awayMapₐ (Algebra.ofId R R') f
      (algebraMap R (Localization.Away f) x) = 0
  rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply, sub_self]

/-- The canonical Beauville-Laszlo Cech short complex for `(φ, f)`. -/
@[stacks 0BNR, stacks 0F1Q "the Beauville-Laszlo Cech sequence"]
noncomputable def beauvilleLaszloCechSequence
    (φ : R →+* R') (f : R) :
    let _ : Algebra R R' := φ.toAlgebra
    ShortComplex (ModuleCat R) :=
  let _ : Algebra R R' := φ.toAlgebra
  ModuleCat.shortComplexOfCompEqZero
    (beauvilleLaszloCechLeftMap φ f)
    (beauvilleLaszloCechRightMap φ f)
    (beauvilleLaszloCech_comp_eq_zero φ f)

/-- A Beauville-Laszlo glueing pair consists of compatible positive-power quotients and a short
exact Beauville-Laszlo Cech sequence. -/
@[stacks 0BNR "Beauville-Laszlo glueing pair"]
class IsBeauvilleLaszloGlueingPairAlong
    (φ : R →+* R') (f : R) : Prop where
  /-- Every positive-power quotient comparison is bijective. -/
  quotientMapBijective :
    ∀ n : ℕ+, Function.Bijective (principalPowerIdealImageQuotientMap φ f n)
  /-- The associated Beauville-Laszlo Cech sequence is short exact. -/
  shortExact :
    let _ : Algebra R R' := φ.toAlgebra
    (beauvilleLaszloCechSequence φ f).ShortExact

/-- Lemma 15.91.6 (1): positive-power quotient bijectivity makes the right Cech map
surjective. -/
@[stacks 0BNR "Lemma 15.91.6 (1)"]
theorem beauvilleLaszloCechRightMap_surjective_of_principalPowerQuotientMapBijective
    (φ : R →+* R') (f : R)
    (hquot : ∀ n : ℕ+, Function.Bijective (principalPowerIdealImageQuotientMap φ f n)) :
    let _ : Algebra R R' := φ.toAlgebra
    Function.Surjective
      (beauvilleLaszloCechRightMap φ f :
        R' × Localization.Away f →ₗ[R] Localization.Away (algebraMap R R' f)) := by
  letI : Algebra R R' := φ.toAlgebra
  have hquotSucc (n : ℕ) :
      Function.Bijective (principalPowerIdealImageQuotientMap φ f (n + 1)) := by
    exact hquot n.succPNat
  dsimp only
  let L := Localization.Away f
  let L' := Localization.Away (algebraMap R R' f)
  let A : L →ₐ[R] L' := Localization.awayMapₐ (Algebra.ofId R R') f
  have hcomm (r : R) : A (algebraMap R L r) = algebraMap R' L' (φ r) := by
    change A (algebraMap R L r) = algebraMap R' L' (algebraMap R R' r)
    exact (A.commutes r).trans (IsScalarTower.algebraMap_apply R R' L' r)
  intro z
  obtain ⟨a, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq
    (M := Submonoid.powers (φ f)) z
  cases n with
  | zero =>
    refine ⟨(a, 0), ?_⟩
    apply IsLocalization.eq_mk'_iff_mul_eq.mpr
    change (algebraMap R' L' a - A 0) * algebraMap R' L' ((φ f) ^ 0) =
      algebraMap R' L' a
    simp
  | succ n =>
    obtain ⟨q, hq⟩ := (hquotSucc n).2
      (Ideal.Quotient.mk (principalPowerIdeal (φ f) (n + 1)) a)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hb : a - φ b ∈ principalPowerIdeal (φ f) (n + 1) :=
      Ideal.Quotient.eq.mp (by
        simpa only [principalPowerIdealImageQuotientMap, principalPowerIdealQuotientMap,
          Ideal.quotientMap_mk] using hq.symm)
    rw [principalPowerIdeal, principalIdeal, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hb
    obtain ⟨c, hc⟩ := hb
    let s : Submonoid.powers f := ⟨f ^ (n + 1), n + 1, rfl⟩
    have hmap : A (IsLocalization.mk' L b s) *
        algebraMap R' L' ((φ f) ^ (n + 1)) = algebraMap R' L' (φ b) := by
      have h := congrArg A (IsLocalization.mk'_spec L b s)
      rw [map_mul, hcomm, hcomm] at h
      simpa only [s, map_pow] using h
    refine ⟨(c, -IsLocalization.mk' L b s), ?_⟩
    apply IsLocalization.eq_mk'_iff_mul_eq.mpr
    change (algebraMap R' L' c - A (-IsLocalization.mk' L b s)) *
      algebraMap R' L' ((φ f) ^ (n + 1)) = algebraMap R' L' a
    rw [map_neg, sub_neg_eq_add, add_mul, hmap, ← map_mul, ← map_add]
    congr 1
    rw [mul_comm, ← hc, sub_add_cancel]

/-- Lemma 15.91.6 (2): under positive-power quotient bijectivity, left exactness is equivalent to
injectivity on `f`-power torsion. -/
@[stacks 0BNR "Lemma 15.91.6 (2)"]
theorem beauvilleLaszloCechLeftMap_injective_iff_fPowerTorsionToExtension_injective
    (φ : R →+* R') (f : R)
    (hquot : ∀ n : ℕ+, Function.Bijective (principalPowerIdealImageQuotientMap φ f n)) :
    let _ : Algebra R R' := φ.toAlgebra
    Function.Injective
      (beauvilleLaszloCechLeftMap φ f : R →ₗ[R] R' × Localization.Away f) ↔
      Function.Injective (fPowerTorsionToExtension φ f) := by
  letI : Algebra R R' := φ.toAlgebra
  rw [injective_iff_map_eq_zero, injective_iff_map_eq_zero]
  constructor
  · intro h x hx
    apply Subtype.ext
    apply h (x : R)
    apply Prod.ext
    · exact congrArg Subtype.val hx
    · exact (IsLocalization.map_eq_zero_iff (Submonoid.powers f)
        (Localization.Away f) (x : R)).mpr x.property
  · intro h x hx
    have hloc : algebraMap R (Localization.Away f) x = 0 := congrArg Prod.snd hx
    have ht : x ∈ Submodule.torsion' R R (Submonoid.powers f) :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers f)
        (Localization.Away f) x).mp hloc
    have he : fPowerTorsionToExtension φ f ⟨x, ht⟩ = 0 :=
      Subtype.ext (congrArg Prod.fst hx)
    exact congrArg Subtype.val (h ⟨x, ht⟩ he)

/-- Lemma 15.91.6 (3): under positive-power quotient bijectivity, exactness in the middle is
equivalent to surjectivity on `f`-power torsion. -/
@[stacks 0BNR "Lemma 15.91.6 (3)"]
theorem beauvilleLaszloCechMiddle_exact_iff_fPowerTorsionToExtension_surjective
    (φ : R →+* R') (f : R)
    (hquot : ∀ n : ℕ+, Function.Bijective (principalPowerIdealImageQuotientMap φ f n)) :
    let _ : Algebra R R' := φ.toAlgebra
    Function.Exact
      (beauvilleLaszloCechLeftMap φ f : R →ₗ[R] R' × Localization.Away f)
      (beauvilleLaszloCechRightMap φ f :
        R' × Localization.Away f →ₗ[R] Localization.Away (algebraMap R R' f)) ↔
      Function.Surjective (fPowerTorsionToExtension φ f) := by
  letI : Algebra R R' := φ.toAlgebra
  have hquotSucc (n : ℕ) :
      Function.Bijective (principalPowerIdealImageQuotientMap φ f (n + 1)) := by
    exact hquot n.succPNat
  let L := Localization.Away f
  let L' := Localization.Away (algebraMap R R' f)
  let A : L →ₐ[R] L' := Localization.awayMapₐ (Algebra.ofId R R') f
  have hcomm (r : R) : A (algebraMap R L r) = algebraMap R' L' (φ r) := by
    change A (algebraMap R L r) = algebraMap R' L' (algebraMap R R' r)
    exact (A.commutes r).trans (IsScalarTower.algebraMap_apply R R' L' r)
  have htors (x : R') :
      x ∈ Submodule.torsion' R R' (Submonoid.powers f) ↔ algebraMap R' L' x = 0 := by
    constructor
    · rintro ⟨⟨_, n, rfl⟩, hx⟩
      apply (IsLocalization.map_eq_zero_iff (Submonoid.powers (φ f)) L' x).mpr
      refine ⟨⟨(φ f) ^ n, n, rfl⟩, ?_⟩
      change (f ^ n) • x = 0 at hx
      simpa only [Algebra.smul_def, map_pow, RingHom.algebraMap_toAlgebra] using hx
    · intro hx
      obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (φ f)) L' x).mp hx
      refine ⟨⟨f ^ n, n, rfl⟩, ?_⟩
      change (f ^ n) • x = 0
      simpa only [Algebra.smul_def, map_pow, RingHom.algebraMap_toAlgebra] using hn
  constructor
  · intro h x
    have hx : beauvilleLaszloCechRightMap φ f ((x : R'), 0) = 0 := by
      change algebraMap R' L' (x : R') - A 0 = 0
      rw [map_zero, sub_zero]
      exact (htors _).mp x.property
    obtain ⟨a, ha⟩ := (h _).mp hx
    have hloc : algebraMap R L a = 0 := congrArg Prod.snd ha
    refine ⟨⟨a, (IsLocalization.map_eq_zero_iff (Submonoid.powers f) L a).mp hloc⟩, ?_⟩
    exact Subtype.ext (congrArg Prod.fst ha)
  · intro h xy
    constructor
    · rcases xy with ⟨x, y⟩
      intro hxy
      change algebraMap R' L' x - A y = 0 at hxy
      have hxy' := sub_eq_zero.mp hxy
      obtain ⟨b, ⟨_, n, rfl⟩, rfl⟩ :=
        IsLocalization.exists_mk'_eq (M := Submonoid.powers f) y
      let s : Submonoid.powers f := ⟨f ^ n, n, rfl⟩
      have hspec : A (IsLocalization.mk' L b s) *
          algebraMap R' L' ((φ f) ^ n) = algebraMap R' L' (φ b) := by
        have hh := congrArg A (IsLocalization.mk'_spec L b s)
        rw [map_mul, hcomm, hcomm] at hh
        simpa only [s, map_pow] using hh
      have hz : (φ f) ^ n * x - φ b ∈
          Submodule.torsion' R R' (Submonoid.powers f) := by
        apply (htors _).mpr
        rw [map_sub, map_mul, hxy', mul_comm, hspec, sub_self]
      obtain ⟨t, ht⟩ := h ⟨(φ f) ^ n * x - φ b, hz⟩
      have htval : φ (t : R) = (φ f) ^ n * x - φ b := congrArg Subtype.val ht
      have hbt : φ (b + (t : R)) = (φ f) ^ n * x := by
        rw [map_add, htval, add_comm (φ b), sub_add_cancel]
      have hdiv : f ^ n ∣ b + (t : R) := by
        cases n with
        | zero => simp
        | succ n =>
          have he : Ideal.Quotient.mk (principalPowerIdeal f (n + 1))
              (b + (t : R)) = 0 := by
            apply (hquotSucc n).1
            rw [map_zero]
            change Ideal.Quotient.mk (principalPowerIdeal (φ f) (n + 1))
              (φ (b + (t : R))) = 0
            rw [hbt]
            apply Ideal.Quotient.eq_zero_iff_mem.mpr
            rw [principalPowerIdeal, principalIdeal, Ideal.span_singleton_pow,
              Ideal.mem_span_singleton]
            exact dvd_mul_right _ _
          have hm := Ideal.Quotient.eq_zero_iff_mem.mp he
          simpa only [principalPowerIdeal, principalIdeal, Ideal.span_singleton_pow,
            Ideal.mem_span_singleton] using hm
      obtain ⟨a, ha⟩ := hdiv
      have htloc : algebraMap R L (t : R) = 0 :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers f) L (t : R)).mpr t.property
      have hay : algebraMap R L a = IsLocalization.mk' L b s := by
        apply IsLocalization.eq_mk'_iff_mul_eq.mpr
        change algebraMap R L a * algebraMap R L (f ^ n) = algebraMap R L b
        rw [← map_mul, mul_comm a, ← ha, map_add, htloc, add_zero]
      have hdiff : x - φ a ∈ Submodule.torsion' R R' (Submonoid.powers f) := by
        apply (htors _).mpr
        rw [map_sub, ← hcomm, hay, hxy', sub_self]
      obtain ⟨t', ht'⟩ := h ⟨x - φ a, hdiff⟩
      have htval' : φ (t' : R) = x - φ a := congrArg Subtype.val ht'
      have htloc' : algebraMap R L (t' : R) = 0 :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers f) L (t' : R)).mpr t'.property
      refine ⟨a + (t' : R), ?_⟩
      apply Prod.ext
      · change φ (a + (t' : R)) = x
        rw [map_add, htval', add_comm (φ a), sub_add_cancel]
      · change algebraMap R L (a + (t' : R)) = IsLocalization.mk' L b s
        rw [map_add, htloc', add_zero, hay]
    · rintro ⟨a, rfl⟩
      exact LinearMap.congr_fun (beauvilleLaszloCech_comp_eq_zero φ f) a


/-- Lemma 15.91.6: under positive-power quotient bijectivity, the Beauville-Laszlo glueing-pair
condition is equivalent to bijectivity on `f`-power torsion. -/
@[stacks 0BNR "Lemma 15.91.6"]
theorem isBeauvilleLaszloGlueingPairAlong_iff_bijective_fPowerTorsionToExtension
    (φ : R →+* R') (f : R)
    (hquot : ∀ n : ℕ+, Function.Bijective (principalPowerIdealImageQuotientMap φ f n)) :
    let _ : Algebra R R' := φ.toAlgebra
    IsBeauvilleLaszloGlueingPairAlong φ f ↔
      Function.Bijective (fPowerTorsionToExtension φ f) := by
  letI : Algebra R R' := φ.toAlgebra
  constructor
  · intro h
    exact ⟨(beauvilleLaszloCechLeftMap_injective_iff_fPowerTorsionToExtension_injective
        φ f hquot).mp h.shortExact.moduleCat_injective_f,
      (beauvilleLaszloCechMiddle_exact_iff_fPowerTorsionToExtension_surjective
        φ f hquot).mp
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
          h.shortExact.exact)⟩
  · intro h
    refine ⟨hquot, ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_⟩
    · exact (beauvilleLaszloCechMiddle_exact_iff_fPowerTorsionToExtension_surjective
        φ f hquot).mpr h.2
    · exact (beauvilleLaszloCechLeftMap_injective_iff_fPowerTorsionToExtension_injective
        φ f hquot).mpr h.1
    · exact beauvilleLaszloCechRightMap_surjective_of_principalPowerQuotientMapBijective
        φ f hquot

/-- Lemma 15.91.6 specialized to the `(f)`-adic completion. -/
@[stacks 0BNR "Lemma 15.91.6, completion specialization"]
theorem principalAdicCompletion_isBeauvilleLaszloGlueingPairAlong_iff_bijective_fPowerTorsion
    {R : Type u} [CommRing R] (f : R) :
    IsBeauvilleLaszloGlueingPairAlong
      (algebraMap R (principalAdicCompletion f)) f ↔
      Function.Bijective
        (fPowerTorsionToExtension (algebraMap R (principalAdicCompletion f)) f) := by
  apply isBeauvilleLaszloGlueingPairAlong_iff_bijective_fPowerTorsionToExtension
  intro n
  let S := principalAdicCompletion f
  let σ : R →+* S := algebraMap R S
  have hfg : (principalIdeal f).FG := Submodule.fg_span_singleton f
  have hpow : (principalPowerIdeal (σ f) n).restrictScalars R =
      (AdicCompletion.eval (principalIdeal f) R n).ker := by
    rw [← AdicCompletion.pow_smul_top_eq_ker_eval (M := R) (n := (n : ℕ)) hfg,
      Ideal.smul_top_eq_map]
    congr 1
    simp only [σ, S, principalAdicCompletion, principalPowerIdeal, principalIdeal,
      Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  have hmem (x : S) : x ∈ principalPowerIdeal (σ f) n ↔
      AdicCompletion.evalₐ (principalIdeal f) n x = 0 := by
    change x ∈ (principalPowerIdeal (σ f) n).restrictScalars R ↔ _
    rw [hpow, LinearMap.mem_ker]
    have he : ((principalIdeal f) ^ (n : ℕ) • ⊤ : Ideal R) =
        (principalIdeal f) ^ (n : ℕ) := by simp
    change AdicCompletion.eval (principalIdeal f) R n x = 0 ↔
      (Ideal.quotientEquivAlgOfEq R he) (AdicCompletion.eval (principalIdeal f) R n x) = 0
    exact (map_eq_zero_iff _ (Ideal.quotientEquivAlgOfEq R he).injective).symm
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hr : σ r ∈ principalPowerIdeal (σ f) n :=
      Ideal.Quotient.eq_zero_iff_mem.mp hq
    have he := (hmem _).mp hr
    simpa [σ, S, principalAdicCompletion, AdicCompletion.algebraMap_apply] using he
  · intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
      (AdicCompletion.evalₐ (principalIdeal f) n x)
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    change Ideal.Quotient.mk (principalPowerIdeal (σ f) n) (σ r) =
      Ideal.Quotient.mk (principalPowerIdeal (σ f) n) x
    apply Ideal.Quotient.eq.mpr
    apply (hmem _).mpr
    rw [map_sub, sub_eq_zero]
    simpa [σ, S, principalAdicCompletion, AdicCompletion.algebraMap_apply] using hr

