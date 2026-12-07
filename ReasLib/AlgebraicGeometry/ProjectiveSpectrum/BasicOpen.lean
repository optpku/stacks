module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import ReasLib.Algebra.Module.LocalizedModule.Away.Map
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Module
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.StandardOpenCover

/-!
# Comparisons between basic-open charts of projective spectra

An inclusion between basic opens defined by positive-degree homogeneous elements induces
canonical comparison maps on ordinary and degree-zero localizations. This module also records
the corresponding localization equivalences, module maps, geometric compatibility, and finite
standard-open refinements.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry
open HomogeneousLocalization

noncomputable section

universe u v w z

namespace AlgebraicGeometry

section

variable {A : Type u} {σ : Type v}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {f g : A} {m n : ℕ}

/-- An inclusion `D₊(g) ⊆ D₊(f)` makes the image of `f` invertible in the ordinary
localization away from `g`. -/
theorem isUnit_localizationAway_of_basicOpen_le (hf : f ∈ 𝒜 m) (hm : 0 < m)
    (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    IsUnit (algebraMap A (Localization.Away g) f) := by
  apply (PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit
    (f := g) (g := f) (S := Localization.Away g)).mp
  intro p hp
  change g ∉ p.asIdeal at hp
  change f ∉ p.asIdeal
  intro hfp
  let q : ProjectiveSpectrum 𝒜 :=
    { asHomogeneousIdeal := p.asIdeal.homogeneousCore 𝒜
      isPrime := p.isPrime.homogeneousCore
      not_irrelevant_le := by
        intro h
        exact hp (Ideal.toIdeal_homogeneousCore_le 𝒜 p.asIdeal
          (h (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hn hg))) }
  have hgq : q ∈ Proj.basicOpen 𝒜 g := by
    intro h
    exact hp (Ideal.toIdeal_homogeneousCore_le 𝒜 p.asIdeal h)
  exact (hgf hgq) (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨m, hf⟩ hfp)

private theorem proj_mul_homogeneous (hf : f ∈ 𝒜 m) {c : A} {e : ℕ} (he : m ≤ e) :
    GradedRing.proj 𝒜 e (f * c) = f * GradedRing.proj 𝒜 (e - m) c := by
  rw [GradedRing.proj_apply, DirectSum.decompose_mul]
  rw [DirectSum.coe_mul_apply_eq_sum_antidiagonal]
  simp only [DirectSum.decompose_of_mem_same 𝒜 hf]
  classical
  rw [Finset.sum_eq_single (m, e - m)]
  · simp only [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hf,
      DirectSum.coe_mul_apply_eq_sum_antidiagonal]
  · intro a ha hne
    have hane : a.1 ≠ m := by
      intro ham
      apply hne
      apply Prod.ext ham
      have hsum : a.1 + a.2 = e := Finset.mem_antidiagonal.mp ha
      omega
    rw [DirectSum.decompose_of_mem_ne 𝒜 hf (Ne.symm hane)]
    simp
  · simp [Finset.mem_antidiagonal, Nat.add_sub_of_le he]

private theorem exists_homogeneous_multiple_of_basicOpen_le_aux
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    ∃ e : ℕ, 0 < e ∧ m ≤ e * n ∧ ∃ a : 𝒜 (e * n - m),
      g ^ e = (a : A) * f := by
  have hu : IsUnit (algebraMap A (Localization.Away g) f) :=
    isUnit_localizationAway_of_basicOpen_le 𝒜 hf hm hg hn hgf
  obtain ⟨e, he⟩ :=
    (IsLocalization.Away.algebraMap_isUnit_iff (S := Localization.Away g) g).mp hu
  obtain ⟨a, ha⟩ := he
  let E := e + m
  have hEm : m ≤ E * n := by
    dsimp [E]
    nlinarith
  let c := a * g ^ m
  have hc : g ^ E = f * c := by
    dsimp [E, c]
    rw [pow_add, ha]
    ring
  let b : 𝒜 (E * n - m) :=
    ⟨GradedRing.proj 𝒜 (E * n - m) c, SetLike.coe_mem _⟩
  refine ⟨E, ?_, hEm, b, ?_⟩
  · dsimp [E]
    omega
  · change g ^ E = GradedRing.proj 𝒜 (E * n - m) c * f
    have hproj := proj_mul_homogeneous 𝒜 hf (c := c) (e := E * n) hEm
    rw [mul_comm, ← hproj, ← hc]
    have hgE : g ^ E ∈ 𝒜 (E * n) := by
      simpa [nsmul_eq_mul] using (SetLike.pow_mem_graded E hg)
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hgE]


/-- An inclusion `D₊(g) ⊆ D₊(f)` makes the degree-zero fraction `f ^ n / g ^ m`
invertible in the homogeneous localization away from `g`. -/
theorem isUnit_homogeneousLocalizationAway_of_basicOpen_le
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    IsUnit (HomogeneousLocalization.Away.isLocalizationElem hg hf) := by
  obtain ⟨e, he, hem, a, ha⟩ :=
    exists_homogeneous_multiple_of_basicOpen_le_aux 𝒜 hf hm hg hn hgf
  have hdeg : m * n + n * (e * n - m) = (e * n) * n := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm n m, Nat.add_sub_of_le]
    · ac_rfl
    · simpa [Nat.mul_comm] using Nat.mul_le_mul_left n hem
  let y : HomogeneousLocalization.Away 𝒜 g :=
    HomogeneousLocalization.Away.mk 𝒜 hg (e * n)
      (g ^ m * (a : A) ^ n) (by
        have hmem := SetLike.mul_mem_graded (SetLike.pow_mem_graded m hg)
          (SetLike.pow_mem_graded n a.2)
        convert hmem using 2
        simpa [nsmul_eq_mul] using hdeg.symm)
  refine isUnit_iff_exists_inv.mpr ⟨y, ?_⟩
  apply HomogeneousLocalization.val_injective _
  simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
    HomogeneousLocalization.Away.val_mk]
  change Localization.mk (f ^ n) _ * Localization.mk (g ^ m * (a : A) ^ n) _ = 1
  rw [Localization.mk_mul]
  rw [← Localization.mk_one]
  apply (Localization.mk_eq_mk_iff).mpr
  rw [Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
  simp only [mul_one]
  calc
    f ^ n * (g ^ m * (a : A) ^ n) = g ^ m * (f ^ n * (a : A) ^ n) := by
      ac_rfl
    _ = g ^ m * (f * (a : A)) ^ n := by rw [mul_pow]
    _ = g ^ m * (g ^ e) ^ n := by rw [mul_comm f (a : A), ha]
    _ = g ^ m * g ^ (e * n) := by rw [pow_mul]

/-- Under an inclusion `D₊(g) ⊆ D₊(f)`, a positive power of `g` is a homogeneous
multiple of `f`. -/
theorem exists_homogeneous_multiple_of_basicOpen_le
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    ∃ e : ℕ, 0 < e ∧ ∃ a : 𝒜 (e * n - m), g ^ e = (a : A) * f := by
  obtain ⟨e, he, _, a, ha⟩ :=
    exists_homogeneous_multiple_of_basicOpen_le_aux 𝒜 hf hm hg hn hgf
  exact ⟨e, he, a, ha⟩

/-- The canonical algebra map from the localization away from `f` to the localization away
from `g`, associated to an inclusion `D₊(g) ⊆ D₊(f)`. -/
noncomputable def localizationAwayToAwayAlgHom
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    Localization.Away f →ₐ[A] Localization.Away g :=
  IsLocalization.Away.liftAlgHom
    (A := A) (S := Localization.Away f) (P := Localization.Away g)
    (f := Algebra.ofId A (Localization.Away g)) f
    (by
      simpa only [Algebra.ofId_apply] using
        isUnit_localizationAway_of_basicOpen_le 𝒜 hf hm hg hn hgf)

/-- The ring-hom view of the canonical comparison between two ordinary localizations. -/
noncomputable def localizationAwayToAwayRingHom
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    Localization.Away f →+* Localization.Away g :=
  (localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toRingHom

/-- The canonical ordinary comparison map agrees with the localization maps on elements of the
base ring. -/
theorem localizationAwayToAwayAlgHom_algebraMap
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) (a : A) :
    localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
        (algebraMap A (Localization.Away f) a) =
      algebraMap A (Localization.Away g) a := by
  exact (localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).commutes a

/-- The ring hom between degree-zero homogeneous localizations induced by an inclusion of
projective basic opens. -/
noncomputable def homogeneousLocalizationAwayToAwayRingHom
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    HomogeneousLocalization.Away 𝒜 f →+* HomogeneousLocalization.Away 𝒜 g := by
  let sourceMap : HomogeneousLocalization.Away 𝒜 f →+* Localization.Away g :=
    (localizationAwayToAwayRingHom 𝒜 hf hm hg hn hgf).comp
      (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f))
  let e := RingEquiv.ofLeftInverse
    (f := algebraMap (HomogeneousLocalization.Away 𝒜 g) (Localization.Away g))
    (h := Classical.choose_spec ((val_injective _).hasLeftInverse))
  exact RingHom.comp
    ((e.symm.toRingHom).comp
      (Subring.inclusion
        (show sourceMap.range ≤
            (algebraMap (HomogeneousLocalization.Away 𝒜 g) (Localization.Away g)).range from
          by
            obtain ⟨e, he, hem, b, hb⟩ :=
              exists_homogeneous_multiple_of_basicOpen_le_aux 𝒜 hf hm hg hn hgf
            rintro _ ⟨z, rfl⟩
            obtain ⟨k, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hf z
            have hdeg : k * m + k * (e * n - m) = (e * k) * n := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_comm k m, Nat.add_sub_of_le]
              · ac_rfl
              · simpa [Nat.mul_comm] using Nat.mul_le_mul_left k hem
            let y : HomogeneousLocalization.Away 𝒜 g :=
              HomogeneousLocalization.Away.mk 𝒜 hg (e * k) (a * (b : A) ^ k) (by
                have hmem := SetLike.mul_mem_graded ha
                  (SetLike.pow_mem_graded k b.2)
                convert hmem using 2
                simpa [nsmul_eq_mul] using hdeg.symm)
            refine ⟨y, ?_⟩
            change HomogeneousLocalization.val y = sourceMap
              (HomogeneousLocalization.Away.mk 𝒜 hf k a ha)
            let v : Localization.Away g :=
              Localization.mk (b : A) ⟨g ^ e, e, rfl⟩
            have hv : algebraMap A (Localization.Away g) f * v = 1 := by
              rw [← Algebra.smul_def, Localization.smul_mk]
              rw [← Localization.mk_one, Localization.mk_eq_mk_iff,
                Localization.r_iff_exists]
              refine ⟨1, ?_⟩
              simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
              simpa [mul_comm] using hb.symm
            have hsmap : sourceMap
                (HomogeneousLocalization.Away.mk 𝒜 hf k a ha) =
                algebraMap A (Localization.Away g) a * v ^ k := by
              change Localization.awayLift (algebraMap A (Localization.Away g)) f
                (isUnit_localizationAway_of_basicOpen_le 𝒜 hf hm hg hn hgf)
                (Localization.mk a ⟨f ^ k, k, rfl⟩) = _
              rw [Localization.awayLift_mk (algebraMap A (Localization.Away g)) f a v hv k]
            rw [HomogeneousLocalization.Away.val_mk, hsmap]
            rw [← Algebra.smul_def]
            dsimp [v]
            rw [Localization.mk_pow]
            rw [Localization.smul_mk]
            rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            refine ⟨1, ?_⟩
            simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
            simp [Algebra.smul_def, SubmonoidClass.coe_pow, pow_mul,
              mul_comm, mul_left_comm, mul_assoc])))
    sourceMap.rangeRestrict

/-- The degree-zero comparison ring hom is compatible with the ordinary comparison after
forgetting the homogeneous grading. -/
theorem homogeneousLocalizationAwayToAwayRingHom_val
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f)
    (x : HomogeneousLocalization.Away 𝒜 f) :
    HomogeneousLocalization.val
        (homogeneousLocalizationAwayToAwayRingHom 𝒜 hf hm hg hn hgf x) =
      localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
        (HomogeneousLocalization.val x) := by
  let e := RingEquiv.ofLeftInverse
    (f := algebraMap (HomogeneousLocalization.Away 𝒜 g) (Localization.Away g))
    (h := Classical.choose_spec ((val_injective _).hasLeftInverse))
  have he (y : (algebraMap (HomogeneousLocalization.Away 𝒜 g)
      (Localization.Away g)).range) : HomogeneousLocalization.val (e.symm y) = y.1 :=
    congrArg Subtype.val (e.apply_symm_apply y)
  exact he _

/-- The degree-zero comparison ring hom commutes with the algebra maps from the degree-zero
piece of the graded ring. -/
theorem homogeneousLocalizationAwayToAwayRingHom_algebraMap
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) (a : 𝒜 0) :
    homogeneousLocalizationAwayToAwayRingHom 𝒜 hf hm hg hn hgf
        (algebraMap (𝒜 0) (HomogeneousLocalization.Away 𝒜 f) a) =
      algebraMap (𝒜 0) (HomogeneousLocalization.Away 𝒜 g) a := by
  apply HomogeneousLocalization.val_injective _
  rw [homogeneousLocalizationAwayToAwayRingHom_val]
  change localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
      (algebraMap A (Localization.Away f) (a : A)) =
    algebraMap A (Localization.Away g) (a : A)
  exact localizationAwayToAwayAlgHom_algebraMap 𝒜 hf hm hg hn hgf (a : A)

/-- The canonical comparison between degree-zero homogeneous localizations as an algebra hom
over the degree-zero piece. -/
noncomputable def homogeneousLocalizationAwayToAwayAlgHom
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    HomogeneousLocalization.Away 𝒜 f →ₐ[𝒜 0] HomogeneousLocalization.Away 𝒜 g where
  __ := homogeneousLocalizationAwayToAwayRingHom 𝒜 hf hm hg hn hgf
  commutes' := homogeneousLocalizationAwayToAwayRingHom_algebraMap 𝒜 hf hm hg hn hgf

/-- The degree-zero comparison algebra hom is compatible with the ordinary comparison after
forgetting the homogeneous grading. -/
theorem homogeneousLocalizationAwayToAwayAlgHom_val
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f)
    (x : HomogeneousLocalization.Away 𝒜 f) :
    HomogeneousLocalization.val
        (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf x) =
      localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
        (HomogeneousLocalization.val x) := by
  exact homogeneousLocalizationAwayToAwayRingHom_val 𝒜 hf hm hg hn hgf x

private theorem homogeneousLocalizationAwayToAwayAlgHom_val_mk_mul
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f)
    (k : ℕ) (a : A) (ha : a ∈ 𝒜 (k • m)) :
    HomogeneousLocalization.val (homogeneousLocalizationAwayToAwayAlgHom
        𝒜 hf hm hg hn hgf (HomogeneousLocalization.Away.mk 𝒜 hf k a ha)) *
      algebraMap A (Localization.Away g) (f ^ k) =
        algebraMap A (Localization.Away g) a := by
  rw [homogeneousLocalizationAwayToAwayAlgHom_val, HomogeneousLocalization.Away.val_mk]
  let F := localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
  change F (Localization.mk a (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)) *
    algebraMap A (Localization.Away g) (f ^ k) = algebraMap A (Localization.Away g) a
  rw [← F.commutes (f ^ k), ← map_mul, Localization.mk_eq_mk',
    IsLocalization.mk'_spec, F.commutes]

private theorem homogeneousLocalizationAwayToAwayAlgHom_mul_isLocalizationElem
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
        (HomogeneousLocalization.Away.isLocalizationElem hf hg) *
      HomogeneousLocalization.Away.isLocalizationElem hg hf = 1 := by
  apply HomogeneousLocalization.val_injective _
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
    homogeneousLocalizationAwayToAwayAlgHom_val]
  let F := localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
  have hp : F (Localization.mk (g ^ m) ⟨f ^ n, n, rfl⟩) *
      algebraMap A (Localization.Away g) (f ^ n) =
        algebraMap A (Localization.Away g) (g ^ m) := by
    rw [← F.commutes (f ^ n), ← map_mul, Localization.mk_eq_mk',
      IsLocalization.mk'_spec, F.commutes]
  have hq : Localization.mk (f ^ n) (⟨g ^ m, m, rfl⟩ : Submonoid.powers g) *
      algebraMap A (Localization.Away g) (g ^ m) =
        algebraMap A (Localization.Away g) (f ^ n) := by
    rw [Localization.mk_eq_mk', IsLocalization.mk'_spec]
  change F (Localization.mk (g ^ m) ⟨f ^ n, n, rfl⟩) *
    Localization.mk (f ^ n) (⟨g ^ m, m, rfl⟩ : Submonoid.powers g) = 1
  apply (IsLocalization.map_units (Localization.Away g)
    (⟨g ^ m, m, rfl⟩ : Submonoid.powers g)).mul_right_cancel
  rw [one_mul, mul_assoc, hq, hp]

/-- The type of the canonical algebra equivalence from the localization of `A_(f)` at the
fraction `g ^ m / f ^ n` to `A_(g)`. -/
abbrev homogeneousLocalizationAwayToAwayAlgEquivType
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :=
  -- Local instance justification (defeq pin): fixes the comparison algebra structure.
  let _ : Algebra (HomogeneousLocalization.Away 𝒜 f) (HomogeneousLocalization.Away 𝒜 g) :=
    (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toAlgebra
  Localization.Away (HomogeneousLocalization.Away.isLocalizationElem hf hg) ≃ₐ[
    HomogeneousLocalization.Away 𝒜 f] HomogeneousLocalization.Away 𝒜 g

/-- The target degree-zero homogeneous localization has the universal property of localization
at the canonical fraction in the source. -/
theorem homogeneousLocalizationAwayToAwayAlgHom_isLocalization
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    -- Local instance justification (defeq pin): fixes the comparison algebra structure.
    let _ : Algebra (HomogeneousLocalization.Away 𝒜 f) (HomogeneousLocalization.Away 𝒜 g) :=
      (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toAlgebra
    IsLocalization.Away (HomogeneousLocalization.Away.isLocalizationElem hf hg)
      (HomogeneousLocalization.Away 𝒜 g) := by
  let t := HomogeneousLocalization.Away.isLocalizationElem hf hg
  let u := HomogeneousLocalization.Away.isLocalizationElem hg hf
  letI : Algebra (HomogeneousLocalization.Away 𝒜 f) (HomogeneousLocalization.Away 𝒜 g) :=
    (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toAlgebra
  constructor
  constructor
  · rintro ⟨_, k, rfl⟩
    rw [map_pow]
    -- The image of `t` has the concrete inverse `u = f ^ n / g ^ m`.
    exact (IsUnit.of_mul_eq_one u
      (homogeneousLocalizationAwayToAwayAlgHom_mul_isLocalizationElem
        𝒜 hf hm hg hn hgf)).pow k
  · intro z
    obtain ⟨k, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hg z
    -- `a / g ^ k` is the image of `(a * g ^ ((m - 1) * k) / f ^ (n * k)) / t ^ k`.
    let b := a * g ^ ((m - 1) * k)
    have hb : b ∈ 𝒜 ((n * k) • m) := by
      have hdeg : k * n + ((m - 1) * k) * n = (n * k) * m := by
        have h : m - 1 + 1 = m := Nat.sub_add_cancel hm
        calc
          _ = ((m - 1) + 1) * k * n := by ring
          _ = (n * k) * m := by rw [h]; ring
      convert! SetLike.mul_mem_graded ha
        (SetLike.pow_mem_graded ((m - 1) * k) hg) using 2
      simpa only [nsmul_eq_mul, Nat.cast_id, vadd_eq_add] using hdeg.symm
    let zf := HomogeneousLocalization.Away.mk 𝒜 hf (n * k) b hb
    refine ⟨(zf, ⟨t ^ k, ⟨k, rfl⟩⟩), ?_⟩
    have ht := homogeneousLocalizationAwayToAwayAlgHom_val_mk_mul
      𝒜 hf hm hg hn hgf n (g ^ m)
      (show g ^ m ∈ 𝒜 (n • m) from by
        convert! SetLike.pow_mem_graded m hg using 2
        simp only [nsmul_eq_mul, Nat.cast_id]; ring)
    have htk : HomogeneousLocalization.val
        (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf t) ^ k *
          algebraMap A (Localization.Away g) (f ^ (n * k)) =
            algebraMap A (Localization.Away g) (g ^ (m * k)) := by
      simpa only [t, map_pow, mul_pow, pow_mul] using congrArg (fun z ↦ z ^ k) ht
    have hmk : m * k = k + (m - 1) * k := by
      calc
        m * k = ((m - 1) + 1) * k := by rw [Nat.sub_add_cancel hm]
        _ = k + (m - 1) * k := by ring
    have hz : Localization.mk a (⟨g ^ k, k, rfl⟩ : Submonoid.powers g) *
        algebraMap A (Localization.Away g) (g ^ (m * k)) =
          algebraMap A (Localization.Away g) b := by
      rw [hmk, pow_add, map_mul, ← mul_assoc, Localization.mk_eq_mk',
        IsLocalization.mk'_spec, ← map_mul]
    apply HomogeneousLocalization.val_injective _
    rw [HomogeneousLocalization.val_mul]
    change HomogeneousLocalization.val (HomogeneousLocalization.Away.mk 𝒜 hg k a ha) *
        HomogeneousLocalization.val
          (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf (t ^ k)) =
      HomogeneousLocalization.val
        (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf zf)
    rw [map_pow, HomogeneousLocalization.val_pow, HomogeneousLocalization.Away.val_mk]
    apply (show IsUnit (algebraMap A (Localization.Away g) (f ^ (n * k))) from by
      rw [map_pow]
      exact (isUnit_localizationAway_of_basicOpen_le 𝒜 hf hm hg hn hgf).pow _).mul_right_cancel
    rw [mul_assoc, htk, hz]
    exact (homogeneousLocalizationAwayToAwayAlgHom_val_mk_mul
      𝒜 hf hm hg hn hgf (n * k) b hb).symm
  · intro a b h
    obtain ⟨i, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hf a
    obtain ⟨j, b, hb, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hf b
    change homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
        (HomogeneousLocalization.Away.mk 𝒜 hf i a ha) =
      homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
        (HomogeneousLocalization.Away.mk 𝒜 hf j b hb) at h
    have heq : algebraMap A (Localization.Away g) (a * f ^ j) =
        algebraMap A (Localization.Away g) (b * f ^ i) := by
      have h' := congrArg HomogeneousLocalization.val h
      rw [map_mul, map_mul,
        ← homogeneousLocalizationAwayToAwayAlgHom_val_mk_mul 𝒜 hf hm hg hn hgf i a ha,
        ← homogeneousLocalizationAwayToAwayAlgHom_val_mk_mul 𝒜 hf hm hg hn hgf j b hb,
        h']
      ring
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (x := g) heq
    refine ⟨⟨t ^ k, k, rfl⟩, ?_⟩
    apply HomogeneousLocalization.val_injective _
    dsimp only [t, HomogeneousLocalization.Away.isLocalizationElem]
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul,
      SubmonoidClass.coe_pow, mul_one]
    have hmk : m * k = (m - 1) * k + k := by
      calc
        m * k = ((m - 1) + 1) * k := by rw [Nat.sub_add_cancel hm]
        _ = (m - 1) * k + k := by ring
    simp only [← pow_mul, hmk, pow_add]
    linear_combination (f ^ (n * k) * g ^ ((m - 1) * k)) * hk

/-- Localizing `A_(f)` at the canonical fraction `g ^ m / f ^ n` gives the canonical algebra
equivalence with `A_(g)`. -/
noncomputable def homogeneousLocalizationAwayToAwayAlgEquiv
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    homogeneousLocalizationAwayToAwayAlgEquivType 𝒜 hf hm hg hn hgf := by
  -- Local instance justification (defeq pin): fixes the comparison algebra structure.
  let _ : Algebra (HomogeneousLocalization.Away 𝒜 f) (HomogeneousLocalization.Away 𝒜 g) :=
    (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toAlgebra
  -- Local instance justification (defeq pin): fixes the ring localization structure.
  let _ : IsLocalization.Away (HomogeneousLocalization.Away.isLocalizationElem hf hg)
      (HomogeneousLocalization.Away 𝒜 g) :=
    homogeneousLocalizationAwayToAwayAlgHom_isLocalization 𝒜 hf hm hg hn hgf
  exact IsLocalization.algEquiv
    (Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem hf hg))
    (Localization.Away (HomogeneousLocalization.Away.isLocalizationElem hf hg))
    (HomogeneousLocalization.Away 𝒜 g)

/-- The canonical algebra equivalence acts by the equivalence supplied by the localization
universal property. -/
theorem homogeneousLocalizationAwayToAwayAlgEquiv_apply
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f)
    (x : Localization.Away (HomogeneousLocalization.Away.isLocalizationElem hf hg)) :
    -- Local instance justification (defeq pin): fixes the comparison algebra structure.
    let _ : Algebra (HomogeneousLocalization.Away 𝒜 f) (HomogeneousLocalization.Away 𝒜 g) :=
      (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toAlgebra
    -- Local instance justification (defeq pin): fixes the ring localization structure.
    let _ : IsLocalization.Away (HomogeneousLocalization.Away.isLocalizationElem hf hg)
        (HomogeneousLocalization.Away 𝒜 g) :=
      homogeneousLocalizationAwayToAwayAlgHom_isLocalization 𝒜 hf hm hg hn hgf
    homogeneousLocalizationAwayToAwayAlgEquiv 𝒜 hf hm hg hn hgf x =
      IsLocalization.algEquiv
        (Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem hf hg))
        (Localization.Away (HomogeneousLocalization.Away.isLocalizationElem hf hg))
        (HomogeneousLocalization.Away 𝒜 g) x := by
  rfl

/-- The canonical linear comparison map between ordinary localizations of a module. -/
noncomputable def localizationAwayToAwayModuleMap
    {M : Type w} [AddCommMonoid M] [Module A M]
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    -- Local instance justification (defeq pin): fixes the restricted scalar action.
    let _ : Module (Localization.Away f) (LocalizedModule.Away g M) :=
      Module.compHom (LocalizedModule.Away g M)
        (localizationAwayToAwayRingHom 𝒜 hf hm hg hn hgf)
    LocalizedModule.Away f M →ₗ[Localization.Away f] LocalizedModule.Away g M := by
  -- Local instance justification (defeq pin): fixes the restricted scalar action.
  let _ : Module (Localization.Away f) (LocalizedModule.Away g M) :=
    Module.compHom (LocalizedModule.Away g M)
      (localizationAwayToAwayRingHom 𝒜 hf hm hg hn hgf)
  let baseMap := LocalizedModule.Away.mapOfIsUnit (M := M) f g
    (isUnit_localizationAway_of_basicOpen_le 𝒜 hf hm hg hn hgf)
  exact
    { toFun := baseMap
      map_add' := baseMap.map_add
      map_smul' := by
        intro r x
        let F := localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
        let T := TensorProduct.map F.toLinearMap (LinearMap.id (R := A) (M := M))
        change (LocalizedModule.equivTensorProduct (Submonoid.powers g) M).symm
            (T ((LocalizedModule.equivTensorProduct (Submonoid.powers f) M) (r • x))) =
          F r • (LocalizedModule.equivTensorProduct (Submonoid.powers g) M).symm
            (T ((LocalizedModule.equivTensorProduct (Submonoid.powers f) M) x))
        apply (LocalizedModule.equivTensorProduct (Submonoid.powers g) M).injective
        simp only [map_smul, LinearEquiv.apply_symm_apply]
        generalize (LocalizedModule.equivTensorProduct (Submonoid.powers f) M) x = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [T, TensorProduct.smul_tmul', ← map_mul]
        | add a b ha hb => simp_all [smul_add] }

/-- The ordinary localized-module comparison sends an original module element to its canonical
image in the target localization. -/
theorem localizationAwayToAwayModuleMap_mkLinearMap
    {M : Type w} [AddCommMonoid M] [Module A M]
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) (x : M) :
    localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf
        (LocalizedModule.mkLinearMap (Submonoid.powers f) M x) =
      LocalizedModule.mkLinearMap (Submonoid.powers g) M x := by
  exact LocalizedModule.Away.mapOfIsUnit_apply_mk f g
    (isUnit_localizationAway_of_basicOpen_le 𝒜 hf hm hg hn hgf) x

/-- Restricting scalars from `A[f⁻¹]` to `A_(f)` gives the ambient module comparison map used
for degree-zero homogeneous localizations. -/
noncomputable def homogeneousLocalizationAwayToAwayAmbientModuleMap
    {M : Type w} [AddCommGroup M] [Module A M]
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    let sourceMap : HomogeneousLocalization.Away 𝒜 f →+* Localization.Away g :=
      (localizationAwayToAwayRingHom 𝒜 hf hm hg hn hgf).comp
        (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f))
    -- Local instance justification (defeq pin): fixes the restricted scalar action.
    let _ : Module (HomogeneousLocalization.Away 𝒜 f) (LocalizedModule.Away g M) :=
      Module.compHom (LocalizedModule.Away g M) sourceMap
    LocalizedModule.Away f M →ₗ[HomogeneousLocalization.Away 𝒜 f]
      LocalizedModule.Away g M := by
  -- Local instance justification (defeq pin): fixes the restricted scalar action.
  let _ : Module (Localization.Away f) (LocalizedModule.Away g M) :=
    Module.compHom (LocalizedModule.Away g M)
      (localizationAwayToAwayRingHom 𝒜 hf hm hg hn hgf)
  let sourceMap : HomogeneousLocalization.Away 𝒜 f →+* Localization.Away g :=
    (localizationAwayToAwayRingHom 𝒜 hf hm hg hn hgf).comp
      (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f))
  -- Local instance justification (defeq pin): fixes the restricted scalar action.
  let _ : Module (HomogeneousLocalization.Away 𝒜 f) (LocalizedModule.Away g M) :=
    Module.compHom (LocalizedModule.Away g M) sourceMap
  exact
    { toFun := localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf
      map_add' := (localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf).map_add
      map_smul' := by
        intro r x
        exact (localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf).map_smul
          (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f) r) x }

private theorem localizationAwayToAwayModuleMap_mk_pow
    {M : Type w} [AddCommMonoid M] [Module A M]
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f)
    (e : ℕ) (c : A) (hc : g ^ e = c * f) (k : ℕ) (x : M) :
    localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf
        (LocalizedModule.mk x (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)) =
      LocalizedModule.mk (c ^ k • x) (⟨g ^ (e * k), e * k, rfl⟩ : Submonoid.powers g) := by
  let v : Localization.Away g := Localization.mk c ⟨g ^ e, e, rfl⟩
  have hv : algebraMap A (Localization.Away g) f * v = 1 := by
    rw [← Algebra.smul_def, Localization.smul_mk]
    rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one]
    exact (mul_comm f c).trans hc.symm
  have hF : localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
      (Localization.mk 1 (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)) = v ^ k := by
    change Localization.awayLift (algebraMap A (Localization.Away g)) f
      (isUnit_localizationAway_of_basicOpen_le 𝒜 hf hm hg hn hgf)
        (Localization.mk 1 (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)) = v ^ k
    rw [Localization.awayLift_mk (algebraMap A (Localization.Away g)) f 1 v hv k,
      map_one, one_mul]
  change (LocalizedModule.equivTensorProduct (Submonoid.powers g) M).symm
      (TensorProduct.map (localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toLinearMap
        LinearMap.id ((LocalizedModule.equivTensorProduct (Submonoid.powers f) M)
          (LocalizedModule.mk x (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)))) = _
  rw [LocalizedModule.equivTensorProduct_apply_mk, TensorProduct.map_tmul]
  change (LocalizedModule.equivTensorProduct (Submonoid.powers g) M).symm
    (localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
      (Localization.mk 1 (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)) ⊗ₜ[A] x) = _
  rw [hF]
  dsimp [v]
  rw [Localization.mk_pow, LocalizedModule.equivTensorProduct_symm_apply_tmul,
    LocalizedModule.smul'_mk]
  congr 1
  apply Subtype.ext
  simp [pow_mul]

private theorem localizationAwayToAwayModuleMap_smul_den
    {M : Type w} [AddCommMonoid M] [Module A M]
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) (k : ℕ) (x : M) :
    algebraMap A (Localization.Away g) (f ^ k) •
        localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf
          (LocalizedModule.mk x (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)) =
      LocalizedModule.mk x (1 : Submonoid.powers g) := by
  letI : Module (Localization.Away f) (LocalizedModule.Away g M) :=
    Module.compHom (LocalizedModule.Away g M)
      (localizationAwayToAwayRingHom 𝒜 hf hm hg hn hgf)
  have h0 : localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf
      (LocalizedModule.mk x 1) = LocalizedModule.mk x (1 : Submonoid.powers g) := by
    change (LocalizedModule.equivTensorProduct (Submonoid.powers g) M).symm
        (TensorProduct.map (localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toLinearMap
          LinearMap.id ((LocalizedModule.equivTensorProduct (Submonoid.powers f) M)
            (LocalizedModule.mk x 1))) = _
    simp only [LocalizedModule.equivTensorProduct_apply_mk, Localization.mk_one,
      TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply,
      LocalizedModule.equivTensorProduct_symm_apply_tmul_one]
  calc
    _ = localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf
        (algebraMap A (Localization.Away f) (f ^ k) •
          LocalizedModule.mk x (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)) := by
      rw [map_smul]
      change _ = localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
        (algebraMap A (Localization.Away f) (f ^ k)) •
          localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf
            (LocalizedModule.mk x (⟨f ^ k, k, rfl⟩ : Submonoid.powers f))
      rw [localizationAwayToAwayAlgHom_algebraMap]
    _ = localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf (LocalizedModule.mk x 1) := by
      rw [algebraMap_smul, LocalizedModule.smul'_mk]
      congr 1
      exact LocalizedModule.mk_cancel ((⟨f ^ k, k, rfl⟩ : Submonoid.powers f) : Submonoid.powers f) x
    _ = _ := h0

/-- The ambient module comparison preserves the degree-zero parts of the two homogeneous
localizations. -/
theorem homogeneousLocalizationAwayToAwayAmbientModuleMap_mem_awayDegreeZeroPart
    {M : Type w} [AddCommGroup M] [Module A M]
    {τ : Type z} [SetLike τ M] [AddSubmonoidClass τ M]
    (ℳ : ℕ → τ) [SetLike.GradedSMul 𝒜 ℳ]
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) {x : LocalizedModule.Away f M}
    (hx : x ∈ HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨f, hf⟩) :
    homogeneousLocalizationAwayToAwayAmbientModuleMap 𝒜 hf hm hg hn hgf x ∈
      HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩ := by
  obtain ⟨k, a, rfl⟩ :=
    (HomogeneousLocalization.Away.Module.mem_degreeZeroPart_iff 𝒜 ℳ ⟨f, hf⟩).mp hx
  obtain ⟨e, he, hem, c, hc⟩ :=
    exists_homogeneous_multiple_of_basicOpen_le_aux 𝒜 hf hm hg hn hgf
  change localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf
      (LocalizedModule.mk (a : M) (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)) ∈ _
  rw [localizationAwayToAwayModuleMap_mk_pow 𝒜 hf hm hg hn hgf e c hc]
  have hdeg : k * (e * n - m) + k * m = (e * k) * n := by
    rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel]
    · ring
    · exact Nat.mul_le_mul_left k hem
  have hmem : (c : A) ^ k • (a : M) ∈ ℳ ((e * k) • n) := by
    convert! SetLike.GradedSMul.smul_mem (SetLike.pow_mem_graded k c.2) a.2 using 2
    simpa only [nsmul_eq_mul, Nat.cast_id, vadd_eq_add] using hdeg.symm
  change ∃ i, ∃ b : ℳ i, ∃ s : 𝒜 i, ∃ hs : (s : A) ∈ Submonoid.powers g,
    LocalizedModule.mk ((c : A) ^ k • (a : M)) (⟨g ^ (e * k), e * k, rfl⟩ : Submonoid.powers g) =
      LocalizedModule.mk (b : M) ⟨(s : A), hs⟩
  exact ⟨(e * k) • n, ⟨_, hmem⟩,
    ⟨g ^ (e * k), SetLike.pow_mem_graded (e * k) hg⟩, ⟨e * k, rfl⟩, rfl⟩

/-- The scalar action on the ambient target module is compatible with the degree-zero
comparison algebra map. -/
theorem homogeneousLocalizationAwayToAwayAmbientCodomain_isScalarTower
    {M : Type w} [AddCommGroup M] [Module A M]
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    -- Local instance justification (defeq pin): fixes the comparison algebra structure.
    let _ : Algebra (HomogeneousLocalization.Away 𝒜 f) (HomogeneousLocalization.Away 𝒜 g) :=
      (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toAlgebra
    let sourceMap : HomogeneousLocalization.Away 𝒜 f →+* Localization.Away g :=
      (localizationAwayToAwayRingHom 𝒜 hf hm hg hn hgf).comp
        (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f))
    -- Local instance justification (defeq pin): fixes the restricted scalar action.
    let _ : Module (HomogeneousLocalization.Away 𝒜 f) (LocalizedModule.Away g M) :=
      Module.compHom (LocalizedModule.Away g M) sourceMap
    IsScalarTower (HomogeneousLocalization.Away 𝒜 f) (HomogeneousLocalization.Away 𝒜 g)
      (LocalizedModule.Away g M) := by
  letI := (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toAlgebra
  let sourceMap : HomogeneousLocalization.Away 𝒜 f →+* Localization.Away g :=
    (localizationAwayToAwayRingHom 𝒜 hf hm hg hn hgf).comp
      (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f))
  letI : Module (HomogeneousLocalization.Away 𝒜 f) (LocalizedModule.Away g M) :=
    Module.compHom (LocalizedModule.Away g M) sourceMap
  apply IsScalarTower.of_algebraMap_smul
  intro r x
  change (HomogeneousLocalization.val
      (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf r)) • x =
    (localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
      (HomogeneousLocalization.val r)) • x
  rw [homogeneousLocalizationAwayToAwayAlgHom_val]

/-- The map on affine spectra induced by the degree-zero comparison is an open immersion. -/
theorem homogeneousLocalizationAwayToAwaySpecMap_isOpenImmersion
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    IsOpenImmersion
      (Spec.map
        (CommRingCat.ofHom
          (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toRingHom)) := by
  letI := (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toAlgebra
  letI := homogeneousLocalizationAwayToAwayAlgHom_isLocalization 𝒜 hf hm hg hn hgf
  exact IsOpenImmersion.of_isLocalization
    (HomogeneousLocalization.Away.isLocalizationElem hf hg)

set_option maxHeartbeats 800000 in
/-- The affine-chart identifications of two projective basic opens intertwine their inclusion
with the morphism induced by the degree-zero comparison algebra map. -/
theorem Proj.basicOpenIsoSpec_homOfLE
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    ((Proj.basicOpenIsoSpec 𝒜 g hg hn).hom ≫
        Spec.map
          (CommRingCat.ofHom
            (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toRingHom)) =
      ((Proj 𝒜).homOfLE hgf : (Proj.basicOpen 𝒜 g).toScheme ⟶
        (Proj.basicOpen 𝒜 f).toScheme) ≫
        (Proj.basicOpenIsoSpec 𝒜 f hf hm).hom := by
  have hres :
      CommRingCat.ofHom (homogeneousLocalizationAwayToAwayAlgHom
          𝒜 hf hm hg hn hgf).toRingHom ≫ Proj.awayToSection 𝒜 g =
        Proj.awayToSection 𝒜 f ≫ (Proj 𝒜).presheaf.map (homOfLE hgf).op := by
    ext a
    apply Subtype.ext
    ext ⟨p, hp⟩
    simp only [homOfLE_leOfHom, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    erw [ProjectiveSpectrum.Proj.awayToSection_apply]
    erw [CommRingCat.hom_ofHom, homogeneousLocalizationAwayToAwayAlgHom_val]
    change _ = (((ProjectiveSpectrum.Proj.awayToSection 𝒜 f).hom a).val ⟨p, hgf hp⟩).val
    erw [ProjectiveSpectrum.Proj.awayToSection_apply]
    let ig : Localization.Away g →+* Localization p.asHomogeneousIdeal.toIdeal.primeCompl :=
      IsLocalization.map (M := Submonoid.powers g)
        (T := p.asHomogeneousIdeal.toIdeal.primeCompl) _ (RingHom.id A)
        (Submonoid.powers_le.mpr hp)
    let iF : Localization.Away f →+* Localization p.asHomogeneousIdeal.toIdeal.primeCompl :=
      IsLocalization.map (M := Submonoid.powers f)
        (T := p.asHomogeneousIdeal.toIdeal.primeCompl) _ (RingHom.id A)
        (Submonoid.powers_le.mpr (hgf hp))
    have heq : ig.comp (localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toRingHom = iF := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      ext x
      change ig (localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
          (algebraMap A (Localization.Away f) x)) =
        iF (algebraMap A (Localization.Away f) x)
      erw [localizationAwayToAwayAlgHom_algebraMap]
      simp only [ig, iF, IsLocalization.map_eq, RingHom.id_apply]
    exact RingHom.congr_fun heq (HomogeneousLocalization.val a)
  simp only [Proj.basicOpenIsoSpec_hom]
  rw [Proj.basicOpenToSpec, Category.assoc, ← Spec.map_comp, hres, Spec.map_comp,
    Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc]
  rfl

section DegreeZeroModule

variable {M : Type w} [AddCommGroup M] [Module A M]
variable {τ : Type z} [SetLike τ M] [AddSubmonoidClass τ M]
variable (ℳ : ℕ → τ) [SetLike.GradedSMul 𝒜 ℳ]

/-- The type of the canonical degree-zero module comparison over the map `A_(f) → A_(g)`. -/
abbrev homogeneousLocalizationAwayToAwayDegreeZeroModuleMapType
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :=
  -- Local instance justification (defeq pin): fixes the comparison algebra structure.
  let _ : Algebra (HomogeneousLocalization.Away 𝒜 f) (HomogeneousLocalization.Away 𝒜 g) :=
    (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toAlgebra
  let sourceMap : HomogeneousLocalization.Away 𝒜 f →+* Localization.Away g :=
    (localizationAwayToAwayRingHom 𝒜 hf hm hg hn hgf).comp
      (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f))
  -- Local instance justification (defeq pin): fixes the restricted scalar action.
  let _ : Module (HomogeneousLocalization.Away 𝒜 f) (LocalizedModule.Away g M) :=
    Module.compHom (LocalizedModule.Away g M) sourceMap
  -- Local instance justification (defeq pin): fixes the scalar tower for the ambient module.
  let _ : IsScalarTower (HomogeneousLocalization.Away 𝒜 f) (HomogeneousLocalization.Away 𝒜 g)
      (LocalizedModule.Away g M) :=
    homogeneousLocalizationAwayToAwayAmbientCodomain_isScalarTower 𝒜 hf hm hg hn hgf
  -- Local instance justification (defeq pin): fixes the restricted scalar action on degree zero.
  let _ : Module (HomogeneousLocalization.Away 𝒜 f)
      (HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩) :=
    Module.compHom (HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩)
      (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toRingHom
  HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨f, hf⟩ →ₗ[
    HomogeneousLocalization.Away 𝒜 f]
    HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩

/-- The canonical comparison between the degree-zero parts of two localized graded modules. -/
noncomputable def homogeneousLocalizationAwayToAwayDegreeZeroModuleMap
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    homogeneousLocalizationAwayToAwayDegreeZeroModuleMapType 𝒜 ℳ hf hm hg hn hgf := by
  -- Local instance justification (defeq pin): fixes the comparison algebra structure.
  let _ : Algebra (HomogeneousLocalization.Away 𝒜 f) (HomogeneousLocalization.Away 𝒜 g) :=
    (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toAlgebra
  let sourceMap : HomogeneousLocalization.Away 𝒜 f →+* Localization.Away g :=
    (localizationAwayToAwayRingHom 𝒜 hf hm hg hn hgf).comp
      (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f))
  -- Local instance justification (defeq pin): fixes the restricted scalar action.
  let _ : Module (HomogeneousLocalization.Away 𝒜 f) (LocalizedModule.Away g M) :=
    Module.compHom (LocalizedModule.Away g M) sourceMap
  -- Local instance justification (defeq pin): fixes the scalar tower for the ambient module.
  let _ : IsScalarTower (HomogeneousLocalization.Away 𝒜 f) (HomogeneousLocalization.Away 𝒜 g)
      (LocalizedModule.Away g M) :=
    homogeneousLocalizationAwayToAwayAmbientCodomain_isScalarTower 𝒜 hf hm hg hn hgf
  -- Local instance justification (defeq pin): fixes the restricted scalar action on degree zero.
  let _ : Module (HomogeneousLocalization.Away 𝒜 f)
      (HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩) :=
    Module.compHom (HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩)
      (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toRingHom
  exact
    { toFun := fun x ↦
        ⟨homogeneousLocalizationAwayToAwayAmbientModuleMap 𝒜 hf hm hg hn hgf x,
          homogeneousLocalizationAwayToAwayAmbientModuleMap_mem_awayDegreeZeroPart
            𝒜 ℳ hf hm hg hn hgf x.2⟩
      map_add' := by
        intro x y
        ext
        simp
      map_smul' := by
        intro r x
        apply Subtype.ext
        change homogeneousLocalizationAwayToAwayAmbientModuleMap 𝒜 hf hm hg hn hgf
            (r • (x : LocalizedModule.Away f M)) =
          HomogeneousLocalization.val
            (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf r) •
              homogeneousLocalizationAwayToAwayAmbientModuleMap 𝒜 hf hm hg hn hgf
                (x : LocalizedModule.Away f M)
        rw [homogeneousLocalizationAwayToAwayAlgHom_val]
        exact (homogeneousLocalizationAwayToAwayAmbientModuleMap
          𝒜 hf hm hg hn hgf).map_smul r (x : LocalizedModule.Away f M) }

/-- The degree-zero module comparison agrees with the ordinary localized-module comparison on
underlying elements. -/
theorem homogeneousLocalizationAwayToAwayDegreeZeroModuleMap_val
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f)
    (x : HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨f, hf⟩) :
    (homogeneousLocalizationAwayToAwayDegreeZeroModuleMap 𝒜 ℳ hf hm hg hn hgf x :
        LocalizedModule.Away g M) =
      localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf x := by
  rfl

/-- Extract a power-denominator representative directly from the carrier, independently of the
proof fields making that carrier a submodule. -/
private theorem exists_powMkHomogeneous_of_mem_degreeZeroPartSet
    (hg : g ∈ 𝒜 n) {x : LocalizedModule.Away g M}
    (hx : x ∈ HomogeneousLocalization.Module.degreeZeroPartSet 𝒜 ℳ (Submonoid.powers g)) :
    ∃ k, ∃ a : ℳ (k • n),
      x = HomogeneousLocalization.Away.Module.powMkHomogeneous 𝒜 ℳ ⟨g, hg⟩ k a := by
  change ∃ i, ∃ a : ℳ i, ∃ s : 𝒜 i, ∃ hs : (s : A) ∈ Submonoid.powers g,
    x = LocalizedModule.mk (a : M) ⟨(s : A), hs⟩ at hx
  rcases hx with ⟨i, a, s, hs, rfl⟩
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff (s : A) g).mp hs
  by_cases hzero : g ^ k = 0
  · have hz : (0 : A) ∈ Submonoid.powers g := by
      rw [← hzero]
      exact ⟨k, rfl⟩
    letI := LocalizedModule.subsingleton (M := M) hz
    exact ⟨k, 0, Subsingleton.elim _ _⟩
  · have hi : i = k • n :=
      DirectSum.degree_eq_of_mem_mem 𝒜 s.2
        (hk ▸ SetLike.pow_mem_graded k hg) (hk ▸ hzero)
    subst i
    refine ⟨k, a, ?_⟩
    congr 1
    exact Subtype.ext hk.symm

/-- The target degree-zero localized module has the universal property of localization of the
source at the canonical fraction. -/
theorem homogeneousLocalizationAwayToAwayDegreeZeroModuleMap_isLocalizedModule
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    -- Local instance justification (defeq pin): fixes the comparison algebra structure.
    let _ : Algebra (HomogeneousLocalization.Away 𝒜 f) (HomogeneousLocalization.Away 𝒜 g) :=
      (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toAlgebra
    -- Local instance justification (defeq pin): fixes the restricted scalar action on degree zero.
    let _ : Module (HomogeneousLocalization.Away 𝒜 f)
        (HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩) :=
      Module.compHom (HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩)
        (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toRingHom
    IsLocalizedModule.Away (HomogeneousLocalization.Away.isLocalizationElem hf hg)
      (homogeneousLocalizationAwayToAwayDegreeZeroModuleMap 𝒜 ℳ hf hm hg hn hgf) := by
  let Rf := HomogeneousLocalization.Away 𝒜 f
  let Rg := HomogeneousLocalization.Away 𝒜 g
  let t : Rf := HomogeneousLocalization.Away.isLocalizationElem hf hg
  let u : Rg := HomogeneousLocalization.Away.isLocalizationElem hg hf
  letI : Algebra Rf Rg :=
    (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toAlgebra
  let Nf := HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨f, hf⟩
  let Ng := HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩
  letI : Module Rf Ng :=
    Module.compHom Ng (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toRingHom
  constructor
  · rintro ⟨_, k, rfl⟩
    -- Multiplication by `u ^ k` is the actual inverse endomorphism.
    let invScalar : Module.End Rf Ng :=
      { toFun := fun z ↦ (u ^ k) • z
        map_add' := by simp
        map_smul' := by
          intro r z
          change (u ^ k) •
              (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf r • z) =
            homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf r • ((u ^ k) • z)
          exact smul_comm _ _ _ }
    refine ⟨⟨algebraMap Rf (Module.End Rf Ng) (t ^ k), invScalar, ?_, ?_⟩, rfl⟩
    · apply LinearMap.ext
      intro z
      change homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf (t ^ k) •
        ((u ^ k) • z) = z
      rw [← mul_smul, map_pow, ← mul_pow,
        homogeneousLocalizationAwayToAwayAlgHom_mul_isLocalizationElem, one_pow, one_smul]
    · apply LinearMap.ext
      intro z
      change (u ^ k) •
        (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf (t ^ k) • z) = z
      rw [← mul_smul, map_pow, ← mul_pow, mul_comm u,
        homogeneousLocalizationAwayToAwayAlgHom_mul_isLocalizationElem, one_pow, one_smul]
  · intro z
    obtain ⟨k, a, ha⟩ :=
      exists_powMkHomogeneous_of_mem_degreeZeroPartSet 𝒜 ℳ hg z.2
    let b : M := g ^ ((m - 1) * k) • (a : M)
    have hb : b ∈ ℳ ((n * k) • m) := by
      have hdeg : ((m - 1) * k) * n + k * n = (n * k) * m := by
        have h : m - 1 + 1 = m := Nat.sub_add_cancel hm
        calc
          _ = ((m - 1) + 1) * k * n := by ring
          _ = (n * k) * m := by rw [h]; ring
      convert! SetLike.GradedSMul.smul_mem
        (SetLike.pow_mem_graded ((m - 1) * k) hg) a.2 using 2
      simpa only [nsmul_eq_mul, Nat.cast_id, vadd_eq_add] using hdeg.symm
    let zf : Nf :=
      ⟨HomogeneousLocalization.Away.Module.powMkHomogeneous 𝒜 ℳ ⟨f, hf⟩ (n * k) ⟨b, hb⟩,
        (HomogeneousLocalization.Away.Module.mem_degreeZeroPart_iff
          (𝒜 := 𝒜) (ℳ := ℳ) (f := ⟨f, hf⟩)).mpr ⟨n * k, ⟨b, hb⟩, rfl⟩⟩
    refine ⟨(zf, ⟨t ^ k, ⟨k, rfl⟩⟩), ?_⟩
    have ht := homogeneousLocalizationAwayToAwayAlgHom_val_mk_mul
      𝒜 hf hm hg hn hgf n (g ^ m)
      (show g ^ m ∈ 𝒜 (n • m) from by
        convert! SetLike.pow_mem_graded m hg using 2
        simp only [nsmul_eq_mul, Nat.cast_id]; ring)
    have htk : HomogeneousLocalization.val
        (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf t) ^ k *
          algebraMap A (Localization.Away g) (f ^ (n * k)) =
            algebraMap A (Localization.Away g) (g ^ (m * k)) := by
      simpa only [t, map_pow, mul_pow, pow_mul] using congrArg (fun z ↦ z ^ k) ht
    have hmk : m * k = (m - 1) * k + k := by
      calc
        m * k = ((m - 1) + 1) * k := by rw [Nat.sub_add_cancel hm]
        _ = (m - 1) * k + k := by ring
    have hz : algebraMap A (Localization.Away g) (g ^ (m * k)) •
        (z : LocalizedModule.Away g M) = LocalizedModule.mk b 1 := by
      rw [algebraMap_smul, ha, LocalizedModule.smul'_mk]
      apply LocalizedModule.mk_eq.mpr
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_smul, Submonoid.smul_def]
      dsimp [b]
      rw [hmk, pow_add, mul_smul, smul_comm (g ^ k)]
    apply Subtype.ext
    change HomogeneousLocalization.val
        (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf (t ^ k)) •
          (z : LocalizedModule.Away g M) =
      localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf
        (LocalizedModule.mk b ⟨f ^ (n * k), n * k, rfl⟩)
    rw [map_pow, HomogeneousLocalization.val_pow]
    apply (show IsUnit (algebraMap A (Localization.Away g) (f ^ (n * k))) from by
      rw [map_pow]
      exact (isUnit_localizationAway_of_basicOpen_le 𝒜 hf hm hg hn hgf).pow _).smul_left_cancel.mp
    rw [← mul_smul, mul_comm (algebraMap A (Localization.Away g) (f ^ (n * k))), htk, hz,
      localizationAwayToAwayModuleMap_smul_den]
  · intro a b h
    obtain ⟨i, x, hx⟩ :=
      exists_powMkHomogeneous_of_mem_degreeZeroPartSet 𝒜 ℳ hf a.2
    obtain ⟨j, y, hy⟩ :=
      exists_powMkHomogeneous_of_mem_degreeZeroPartSet 𝒜 ℳ hf b.2
    have h' : localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf
        (LocalizedModule.mk (x : M) ⟨f ^ i, i, rfl⟩) =
      localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf
        (LocalizedModule.mk (y : M) ⟨f ^ j, j, rfl⟩) := by
      have hh := congrArg (fun z : Ng ↦ (z : LocalizedModule.Away g M)) h
      change localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf (a : LocalizedModule.Away f M) =
        localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf (b : LocalizedModule.Away f M) at hh
      simpa only [hx, hy] using hh
    have hcross : LocalizedModule.mk (f ^ j • (x : M)) (1 : Submonoid.powers g) =
        LocalizedModule.mk (f ^ i • (y : M)) (1 : Submonoid.powers g) := by
      calc
        _ = algebraMap A (Localization.Away g) (f ^ j) • LocalizedModule.mk (x : M) 1 := by
          rw [algebraMap_smul, LocalizedModule.smul'_mk]
        _ = algebraMap A (Localization.Away g) (f ^ j) •
            (algebraMap A (Localization.Away g) (f ^ i) •
              localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf
                (LocalizedModule.mk (x : M) ⟨f ^ i, i, rfl⟩)) := by
          rw [localizationAwayToAwayModuleMap_smul_den]
        _ = algebraMap A (Localization.Away g) (f ^ i) •
            (algebraMap A (Localization.Away g) (f ^ j) •
              localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf
                (LocalizedModule.mk (y : M) ⟨f ^ j, j, rfl⟩)) := by
          rw [h', smul_comm]
        _ = algebraMap A (Localization.Away g) (f ^ i) • LocalizedModule.mk (y : M) 1 := by
          rw [localizationAwayToAwayModuleMap_smul_den]
        _ = _ := by rw [algebraMap_smul, LocalizedModule.smul'_mk]
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := LocalizedModule.mk_eq.mp hcross
    simp only [Submonoid.smul_def, OneMemClass.coe_one, one_smul] at hk
    refine ⟨⟨t ^ k, k, rfl⟩, ?_⟩
    apply Subtype.ext
    change HomogeneousLocalization.val (t ^ k) • (a : LocalizedModule.Away f M) =
      HomogeneousLocalization.val (t ^ k) • (b : LocalizedModule.Away f M)
    rw [hx, hy, HomogeneousLocalization.val_pow]
    dsimp only [t, HomogeneousLocalization.Away.isLocalizationElem]
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_pow,
      LocalizedModule.mk_smul_mk, LocalizedModule.mk_smul_mk]
    apply LocalizedModule.mk_eq.mpr
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_smul, Submonoid.smul_def, Submonoid.coe_mul,
      SubmonoidClass.coe_pow]
    have hmk : m * k = (m - 1) * k + k := by
      calc
        m * k = ((m - 1) + 1) * k := by rw [Nat.sub_add_cancel hm]
        _ = (m - 1) * k + k := by ring
    simp only [← mul_smul, ← pow_mul, hmk, pow_add]
    convert congrArg (fun z : M ↦ (f ^ (n * k) * g ^ ((m - 1) * k)) • z) hk using 1 <;>
      simp only [← mul_smul] <;> congr 1 <;> ring

/-- The type of the canonical linear equivalence obtained by localizing the degree-zero module
at the canonical fraction. -/
abbrev homogeneousLocalizationAwayToAwayDegreeZeroModuleEquivType
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :=
  -- Local instance justification (defeq pin): fixes the comparison algebra structure.
  let _ : Algebra (HomogeneousLocalization.Away 𝒜 f) (HomogeneousLocalization.Away 𝒜 g) :=
    (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toAlgebra
  -- Local instance justification (defeq pin): fixes the restricted scalar action on degree zero.
  let _ : Module (HomogeneousLocalization.Away 𝒜 f)
      (HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩) :=
    Module.compHom (HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩)
      (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toRingHom
  -- Local instance justification (defeq pin): fixes the localized-module structure.
  let _ : IsLocalizedModule.Away (HomogeneousLocalization.Away.isLocalizationElem hf hg)
      (homogeneousLocalizationAwayToAwayDegreeZeroModuleMap 𝒜 ℳ hf hm hg hn hgf) :=
    homogeneousLocalizationAwayToAwayDegreeZeroModuleMap_isLocalizedModule 𝒜 ℳ
      hf hm hg hn hgf
  LocalizedModule.Away (HomogeneousLocalization.Away.isLocalizationElem hf hg)
      (HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨f, hf⟩) ≃ₗ[
        HomogeneousLocalization.Away 𝒜 f]
    HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩

/-- Localizing the source degree-zero module at the canonical fraction gives the canonical
linear equivalence with the target degree-zero module. -/
noncomputable def homogeneousLocalizationAwayToAwayDegreeZeroModuleEquiv
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    homogeneousLocalizationAwayToAwayDegreeZeroModuleEquivType 𝒜 ℳ hf hm hg hn hgf := by
  -- Local instance justification (defeq pin): fixes the comparison algebra structure.
  let _ : Algebra (HomogeneousLocalization.Away 𝒜 f) (HomogeneousLocalization.Away 𝒜 g) :=
    (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toAlgebra
  -- Local instance justification (defeq pin): fixes the restricted scalar action on degree zero.
  let _ : Module (HomogeneousLocalization.Away 𝒜 f)
      (HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩) :=
    Module.compHom (HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩)
      (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toRingHom
  -- Local instance justification (defeq pin): fixes the localized-module structure.
  let _ : IsLocalizedModule.Away (HomogeneousLocalization.Away.isLocalizationElem hf hg)
      (homogeneousLocalizationAwayToAwayDegreeZeroModuleMap 𝒜 ℳ hf hm hg hn hgf) :=
    homogeneousLocalizationAwayToAwayDegreeZeroModuleMap_isLocalizedModule 𝒜 ℳ
      hf hm hg hn hgf
  exact
    IsLocalizedModule.iso
      (Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem hf hg))
      (homogeneousLocalizationAwayToAwayDegreeZeroModuleMap 𝒜 ℳ hf hm hg hn hgf)

/-- The canonical module equivalence sends a generator of the localization to the degree-zero
comparison map applied to that generator. -/
theorem homogeneousLocalizationAwayToAwayDegreeZeroModuleEquiv_apply_mk
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f)
    (x : HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨f, hf⟩) :
    -- Local instance justification (defeq pin): fixes the comparison algebra structure.
    let _ : Algebra (HomogeneousLocalization.Away 𝒜 f) (HomogeneousLocalization.Away 𝒜 g) :=
      (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toAlgebra
    -- Local instance justification (defeq pin): fixes the restricted scalar action on degree zero.
    let _ : Module (HomogeneousLocalization.Away 𝒜 f)
        (HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩) :=
      Module.compHom (HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩)
        (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toRingHom
    -- Local instance justification (defeq pin): fixes the localized-module structure.
    let _ : IsLocalizedModule.Away (HomogeneousLocalization.Away.isLocalizationElem hf hg)
        (homogeneousLocalizationAwayToAwayDegreeZeroModuleMap 𝒜 ℳ hf hm hg hn hgf) :=
      homogeneousLocalizationAwayToAwayDegreeZeroModuleMap_isLocalizedModule 𝒜 ℳ
        hf hm hg hn hgf
    homogeneousLocalizationAwayToAwayDegreeZeroModuleEquiv 𝒜 ℳ hf hm hg hn hgf
        (LocalizedModule.mk x 1) =
      homogeneousLocalizationAwayToAwayDegreeZeroModuleMap 𝒜 ℳ hf hm hg hn hgf x := by
  letI : Algebra (HomogeneousLocalization.Away 𝒜 f) (HomogeneousLocalization.Away 𝒜 g) :=
    (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toAlgebra
  letI : Module (HomogeneousLocalization.Away 𝒜 f)
      (HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩) :=
    Module.compHom (HomogeneousLocalization.Away.Module.degreeZeroPart 𝒜 ℳ ⟨g, hg⟩)
      (homogeneousLocalizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toRingHom
  letI : IsLocalizedModule.Away (HomogeneousLocalization.Away.isLocalizationElem hf hg)
      (homogeneousLocalizationAwayToAwayDegreeZeroModuleMap 𝒜 ℳ hf hm hg hn hgf) :=
    homogeneousLocalizationAwayToAwayDegreeZeroModuleMap_isLocalizedModule 𝒜 ℳ
      hf hm hg hn hgf
  simpa [homogeneousLocalizationAwayToAwayDegreeZeroModuleEquiv] using
    (IsLocalizedModule.iso_mk_one
      (Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem hf hg))
      (homogeneousLocalizationAwayToAwayDegreeZeroModuleMap 𝒜 ℳ hf hm hg hn hgf) x)

end DegreeZeroModule

/-- Every open cover of a projective basic open admits a finite refinement by positive-degree
homogeneous basic opens. -/
theorem basicOpen_has_finite_refinement_of_open_cover
    (hf : f ∈ 𝒜 m) (hm : 0 < m) {ι : Type w}
    (U : ι → TopologicalSpace.Opens (ProjectiveSpectrum 𝒜))
    (hcover : Proj.basicOpen 𝒜 f ≤ ⨆ i, U i) :
    ∃ V : Proj.StandardOpenCoverOf 𝒜 f,
      ∀ i : V.index, ∃ j, Proj.basicOpen 𝒜 (V.generator i) ≤ U j := by
  classical
  let I := {p : ℕ × A // ∃ j,
    Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 p.1 p.2 * f) ≤ U j}
  let V : I → TopologicalSpace.Opens (ProjectiveSpectrum 𝒜) := fun p ↦
    Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 p.1.1 p.1.2 * f)
  have hV : Proj.basicOpen 𝒜 f ≤ ⨆ i, V i := by
    intro x hx
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover hx)
    obtain ⟨_, ⟨a, rfl⟩, hxa, ha⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Proj.isBasis_basicOpen 𝒜) hj
    rw [Proj.basicOpen_eq_iSup_proj] at hxa
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxa
    have hp : ∃ j, Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 i a * f) ≤ U j := by
      refine ⟨j, fun y hy ↦ ha ?_⟩
      rw [Proj.basicOpen_mul] at hy
      rw [Proj.basicOpen_eq_iSup_proj]
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hy.1⟩
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨⟨(i, a), hp⟩, ?_⟩
    change x ∈ Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 i a * f)
    rw [Proj.basicOpen_mul]
    exact ⟨hi, hx⟩
  obtain ⟨s, hs⟩ := (Proj.isAffineOpen_basicOpen 𝒜 f hf hm).isCompact.elim_finite_subcover
    (fun i : I ↦ (V i : Set (ProjectiveSpectrum 𝒜))) (fun i ↦ (V i).isOpen)
    (by
      intro x hx
      exact Set.mem_iUnion.mpr (TopologicalSpace.Opens.mem_iSup.mp (hV hx)))
  let e : ULift (Fin (Fintype.card s)) ≃ s :=
    Equiv.ulift.trans (Fintype.equivFin s).symm
  refine ⟨{
    fDegree := m
    fMem := hf
    fDegreePos := hm
    index := ULift (Fin (Fintype.card s))
    finiteIndex := inferInstance
    degree := fun i ↦ (e i).1.1.1 + m
    generator := fun i ↦ GradedRing.proj 𝒜 (e i).1.1.1 (e i).1.1.2 * f
    generatorMem := fun i ↦ SetLike.mul_mem_graded (SetLike.coe_mem _) hf
    degreePos := fun i ↦ by dsimp; omega
    cover := ?_ }, ?_⟩
  · apply TopologicalSpace.Opens.ext
    ext x
    change x ∈ Proj.basicOpen 𝒜 f ↔ x ∈ ⨆ i, V (e i).1
    constructor
    · intro hx
      obtain ⟨p, hp'⟩ := Set.mem_iUnion.mp (hs hx)
      obtain ⟨hp, hxp⟩ := Set.mem_iUnion.mp hp'
      obtain ⟨i, hi⟩ := e.surjective ⟨p, hp⟩
      apply TopologicalSpace.Opens.mem_iSup.mpr
      refine ⟨i, ?_⟩
      change x ∈ (V (e i).1 : Set (ProjectiveSpectrum 𝒜))
      rw [hi]
      exact hxp
    · intro hx
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      change x ∈ Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 (e i).1.1.1 (e i).1.1.2 * f) at hi
      rw [Proj.basicOpen_mul] at hi
      exact hi.2
  · intro i
    exact (e i).1.2

/-- A finite family of positive-degree homogeneous basic opens covers `D₊(f)` exactly when the
associated degree-zero fractions span the unit ideal of `A_(f)`. -/
theorem basicOpen_le_iSup_basicOpen_iff_span_eq_top
    (hf : f ∈ 𝒜 m) (hm : 0 < m) {N : ℕ}
    (gs : Fin N → A) (deg : Fin N → ℕ)
    (hgs : ∀ i, gs i ∈ 𝒜 (deg i)) (hdeg : ∀ i, 0 < deg i) :
    Proj.basicOpen 𝒜 f ≤ ⨆ i, Proj.basicOpen 𝒜 (gs i) ↔
      Ideal.span
          (Set.range fun i ↦
            (HomogeneousLocalization.Away.isLocalizationElem hf (hgs i) :
              HomogeneousLocalization.Away 𝒜 f)) =
        ⊤ := by
  rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff]
  have hpre :
      (⨆ i, PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem hf (hgs i))) =
        Proj.awayι 𝒜 f hf hm ⁻¹ᵁ (⨆ i, Proj.basicOpen 𝒜 (gs i)) := by
    rw [Scheme.Hom.preimage_iSup]
    congr 1
    funext i
    exact (Proj.awayι_preimage_basicOpen 𝒜 hf hm (hgs i) (hdeg i)).symm
  rw [hpre]
  constructor
  · intro h
    apply top_unique
    intro x hx
    change Proj.awayι 𝒜 f hf hm x ∈ ⨆ i, Proj.basicOpen 𝒜 (gs i)
    apply h
    rw [← Proj.opensRange_awayι 𝒜 f hf hm]
    exact ⟨x, rfl⟩
  · intro h x hx
    rw [← Proj.opensRange_awayι 𝒜 f hf hm] at hx
    obtain ⟨y, rfl⟩ := hx
    have hy : y ∈ Proj.awayι 𝒜 f hf hm ⁻¹ᵁ (⨆ i, Proj.basicOpen 𝒜 (gs i)) := by
      rw [h]
      trivial
    exact hy

end

end AlgebraicGeometry
