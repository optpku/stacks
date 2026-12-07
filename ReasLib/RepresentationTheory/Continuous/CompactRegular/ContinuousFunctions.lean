module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Algebra.Ring.GeomSum

/-! The regular action on continuous functions on a compact additive group.
All maps below are given by their translation formulas. The function space carries
the supremum norm; this module makes no claim to construct an L² representation. -/

@[expose] public section

noncomputable section

open Topology

namespace CompactAddGroupRegular

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [CompactSpace G]

/-- Right translation, viewed as a linear isometry. -/
def translate (g : G) : C(G, ℂ) ≃ₗᵢ[ℂ] C(G, ℂ) where
  toFun f := ⟨fun x ↦ f (x + g), f.continuous.comp (continuous_id.add continuous_const)⟩
  invFun f := ⟨fun x ↦ f (x - g), f.continuous.comp (continuous_id.sub continuous_const)⟩
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    change ‖(⟨fun x ↦ f (x + g), by fun_prop⟩ : C(G, ℂ))‖ = ‖f‖
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ f.norm_coe_le_norm _
    · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro x
      have h := (ContinuousMap.norm_coe_le_norm
        (⟨fun y ↦ f (y + g), by fun_prop⟩ : C(G, ℂ)) (x - g))
      change ‖f ((x - g) + g)‖ ≤ _ at h
      simpa only [sub_add_cancel] using h

@[simp]
theorem translate_apply (g : G) (f : C(G, ℂ)) (x : G) :
    translate g f x = f (x + g) := rfl

@[simp]
theorem translate_zero (f : C(G, ℂ)) : translate 0 f = f := by
  ext x
  simp

theorem translate_add (g h : G) (f : C(G, ℂ)) :
    translate (g + h) f = translate g (translate h f) := by
  ext x
  simp [add_assoc]

/-- Continuity in both the group element and the continuous function. -/
theorem continuous_translate :
    Continuous (fun p : G × C(G, ℂ) ↦ translate p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp
    ((continuous_fst.snd).prodMk (continuous_snd.add continuous_fst.fst))

theorem continuous_orbit (f : C(G, ℂ)) : Continuous (fun g : G ↦ translate g f) :=
  continuous_translate.comp (continuous_id.prodMk continuous_const)

theorem isCompact_orbit (f : C(G, ℂ)) :
    IsCompact (Set.range (fun g : G ↦ translate g f)) :=
  isCompact_range (continuous_orbit f)

/-- Regular translation detects every nonzero group element, before making any
claim about finite dimensional subrepresentations or continuous characters. -/
theorem exists_translate_ne [T2Space G] {g : G} (hg : g ≠ 0) :
    ∃ f : C(G, ℂ), translate g f ≠ f := by
  obtain ⟨f, h0, hg', _⟩ := exists_continuous_zero_one_of_isClosed
    (s := ({0} : Set G)) (t := {g}) isClosed_singleton isClosed_singleton
    (Set.disjoint_singleton.mpr hg.symm)
  let F : C(G, ℂ) := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  refine ⟨F, fun h ↦ ?_⟩
  have he := congrArg (fun v : C(G, ℂ) ↦ v 0) h
  have hf0 : f 0 = 0 := h0 (Set.mem_singleton _)
  have hfg : f g = 1 := hg' (Set.mem_singleton _)
  simpa [F, hf0, hfg] using he

end CompactAddGroupRegular

namespace CompactRegularTorsion

open Finset

section Algebraic

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Among elements killed by a fixed positive power, the geometric sum is a
unit exactly at the identity. This also handles the zero algebra. -/
theorem isUnit_geomSum_iff {n : ℕ} (hn : n ≠ 0) {a : A} (ha : a ^ n = 1) :
    IsUnit (∑ i ∈ range n, a ^ i) ↔ a = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have hz : (∑ i ∈ range n, a ^ i) * (a - 1) = 0 := by
      rw [geom_sum_mul, ha, sub_self]
    rw [← hv] at hz
    have hz' := congrArg (fun b : A ↦ (↑v⁻¹ : A) * b) hz
    apply sub_eq_zero.mp
    simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using hz'
  · rintro rfl
    have h : IsUnit (n : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
    simpa using h.map (algebraMap ℂ A)

end Algebraic

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- A norm-continuous family of elements of bounded order has an open identity
fiber. No commutativity of the algebra is required. -/
theorem isOpen_identityFiber {X : Type*} [TopologicalSpace X] {f : X → A}
    (hf : Continuous f) {n : ℕ} (hn : n ≠ 0) (hpow : ∀ x, f x ^ n = 1) :
    IsOpen {x | f x = 1} := by
  have he : {x | f x = 1} =
      (fun x ↦ ∑ i ∈ range n, f x ^ i) ⁻¹' {a : A | IsUnit a} := by
    ext x
    exact (isUnit_geomSum_iff hn (hpow x)).symm
  rw [he]
  exact Units.isOpen.preimage (by fun_prop)

/-- Strong continuity suffices in finite dimension. Thus bounded exponent
representations on finite dimensional complex spaces have open kernels. -/
theorem isOpen_identityFiber_finiteDimensional
    {K E : Type*} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (ρ : K →* (E →L[ℂ] E)) (hρ : ∀ v, Continuous (fun g ↦ ρ g v))
    {n : ℕ} (hn : n ≠ 0) (hpow : ∀ g : K, g ^ n = 1) :
    IsOpen {g : K | ρ g = 1} := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  apply isOpen_identityFiber (continuous_clm_apply.mpr hρ) hn
  intro g
  rw [← map_pow, hpow, map_one]

end CompactRegularTorsion
