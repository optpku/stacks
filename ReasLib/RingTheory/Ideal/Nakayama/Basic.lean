module

public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.LocalizedModule.Submodule
public import ReasLib.LinearAlgebra.QuotientByIdeal

@[expose] public section

/-!
# Basic Nakayama criteria

This leaf owns the quotient-map, submodule, and Jacobson/nilpotent forms of
Nakayama's lemma.  Localization criteria live in the sibling
`ReasLib.RingTheory.Ideal.Nakayama.Localization` leaf.
-/

universe u v w

open scoped Pointwise

lemma isNilpotent_le_jacobson {R : Type u} [CommRing R] (I : Ideal R) (hI : IsNilpotent I) :
    I ≤ Ring.jacobson R := by
  rw [← Ideal.jacobson_bot]
  intro x hx
  rw [Ideal.mem_jacobson_bot]
  intro y
  obtain ⟨n, hn⟩ := hI
  have hxy : (x * y) ^ n ∈ (I ^ n : Ideal R) := by
    rw [mul_pow]
    rw [mul_comm]
    exact (I ^ n).mul_mem_left (y ^ n) (Ideal.pow_mem_pow hx n)
  have hnil : IsNilpotent (x * y) := ⟨n, by simpa [hn] using hxy⟩
  simpa [add_comm] using hnil.isUnit_one_add

/-- A submodule contained in the sum of another submodule and its own multiple by a
nilpotent left ideal is contained in the other submodule. No finiteness is needed. -/
theorem Submodule.le_of_le_sup_smul_of_isNilpotent
    {R : Type u} [Semiring R] {M : Type v} [AddCommMonoid M] [Module R M]
    (I : Ideal R) (N P : Submodule R M) (h : P ≤ N ⊔ I • P)
    (hI : IsNilpotent I) : P ≤ N := by
  have hpow : ∀ n : ℕ, P ≤ N ⊔ I ^ n • P := by
    intro n
    induction n with
    | zero => simp [Submodule.pow_zero]
    | succ n ih =>
      calc
        P ≤ N ⊔ I ^ n • P := ih
        _ ≤ N ⊔ I ^ n • (N ⊔ I • P) :=
          sup_le_sup_left (Submodule.smul_mono le_rfl h) N
        _ = N ⊔ I ^ (n + 1) • P := by
          rw [Submodule.smul_sup, ← Submodule.mul_smul, ← Submodule.pow_succ,
            ← sup_assoc, sup_eq_left.mpr (Submodule.smul_le_right : I ^ n • N ≤ N)]
  obtain ⟨n, hn⟩ := hI
  simpa [hn] using hpow n

namespace LinearMap

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

/-- A map into a finite module is surjective when its map modulo an ideal is surjective and the
ideal lies in the Jacobson radical. -/
@[stacks 00DV "Nakayama surjectivity modulo a Jacobson-radical ideal"]
theorem surjective_of_quotientMapByIdeal_surjective_of_le_jacobson
    (f : N →ₗ[R] M) (I : Ideal R) [Module.Finite R M]
    (hquot : Function.Surjective (f.quotientMapByIdeal I))
    (hIjac : I ≤ Ring.jacobson R) : Function.Surjective f := by
  have hIjac' : I ≤ Ideal.jacobson (⊥ : Ideal R) := by
    simpa only [Ideal.jacobson_bot] using hIjac
  apply LinearMap.surjective_of_surjective_comp_mkQ f I hIjac'
  intro y
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, hx⟩ := hquot (Submodule.Quotient.mk m)
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨n, by simpa using hx⟩

/-- A map is surjective when its map modulo a nilpotent ideal is surjective. -/
@[stacks 00DV "Nakayama surjectivity modulo a nilpotent ideal"]
theorem surjective_of_quotientMapByIdeal_surjective_of_isNilpotent
    {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N]
    (f : N →ₗ[R] M) (I : Ideal R) (hquot : Function.Surjective (f.quotientMapByIdeal I))
    (hI : IsNilpotent I) : Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  apply Submodule.le_of_le_sup_smul_of_isNilpotent I f.range ⊤ _ hI
  exact ((LinearMap.quotientMapByIdeal_surjective_iff f I).mp hquot).ge

/-- If a map into a finite module is surjective modulo an ideal, then it becomes surjective after
localizing away from some element congruent to `1` modulo that ideal. -/
@[stacks 00DV "Nakayama localized surjectivity"]
theorem exists_localizedAway_surjective
    (f : N →ₗ[R] M) (I : Ideal R) [Module.Finite R M]
    (hquot : Function.Surjective (f.quotientMapByIdeal I)) :
    ∃ r : R,
      r - 1 ∈ I ∧ Function.Surjective ((LocalizedModule.map (Submonoid.powers r)) f) := by
  obtain ⟨r, hr, hle⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (N := LinearMap.range f) (N' := (⊤ : Submodule R M))
      Module.Finite.fg_top le_top
      ((LinearMap.quotientMapByIdeal_surjective_iff f I).mp hquot).ge
  refine ⟨r, hr, ?_⟩
  have hloc : (LinearMap.range f).localized (Submonoid.powers r) = ⊤ :=
    Submodule.localized_eq_top_of_smul_top_le (Submonoid.powers r)
      (LinearMap.range f) ⟨r, Submonoid.mem_powers r⟩ hle
  have hrange : (LinearMap.range f).localized (Submonoid.powers r) =
      LinearMap.range (LocalizedModule.map (Submonoid.powers r) f) := by
    simpa using
      (Submodule.localized_map_eq_range (Submonoid.powers r) f ⊤ (by simp))
  rw [hrange] at hloc
  exact (LinearMap.range_eq_top).mp hloc

end LinearMap

namespace Module

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- A finite module is subsingleton if multiplication by an ideal in the Jacobson radical already
generates the whole module. -/
@[stacks 00DV "Nakayama subsingleton criterion"]
theorem subsingleton_of_smul_top_eq_top_of_le_jacobson
    (I : Ideal R) [Module.Finite R M]
    (hIM : I • (⊤ : Submodule R M) = ⊤)
    (hIjac : I ≤ Ring.jacobson R) : Subsingleton M := by
  have htopbot : (⊤ : Submodule R M) ≤ (⊥ : Submodule R M) := by
    have hIjac' : I ≤ Ideal.jacobson (⊥ : Ideal R) := by
      simpa only [Ideal.jacobson_bot] using hIjac
    apply Submodule.le_of_le_smul_of_le_jacobson_bot
      (I := I) (N := (⊥ : Submodule R M)) (N' := (⊤ : Submodule R M))
      Module.Finite.fg_top hIjac'
    simpa [hIM]
  refine ⟨fun x y => ?_⟩
  apply sub_eq_zero.mp
  apply (Submodule.mem_bot R).mp
  exact htopbot (Submodule.mem_top)

/-- A module is subsingleton if multiplication by a nilpotent ideal already generates the whole
module. -/
@[stacks 00DV "nilpotent Nakayama subsingleton criterion"]
theorem subsingleton_of_smul_top_eq_top_of_isNilpotent
    {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    (I : Ideal R) (hIM : I • (⊤ : Submodule R M) = ⊤)
    (hI : IsNilpotent I) : Subsingleton M := by
  have htopbot : (⊤ : Submodule R M) ≤ ⊥ :=
    Submodule.le_of_le_sup_smul_of_isNilpotent I ⊥ ⊤ (by simpa [hIM]) hI
  refine ⟨fun x y => ?_⟩
  apply sub_eq_zero.mp
  exact (Submodule.mem_bot R).mp (htopbot (Submodule.mem_top : x - y ∈ (⊤ : Submodule R M)))

end Module

namespace Submodule

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- If a submodule together with an ideal multiple of a finitely generated submodule generates
the ambient module, then it generates after localizing away from an element congruent to `1`
modulo that ideal. The returned element also sends the whole module into the original submodule. -/
@[stacks 00DV "Nakayama localized submodule generation"]
theorem exists_sub_one_mem_and_smul_top_le_of_sup_eq_top
    {I : Ideal R} {N N' : Submodule R M} (hN' : N'.FG) (hMN : N ⊔ I • N' = ⊤) :
    ∃ r : R,
      r - 1 ∈ I ∧ r • (⊤ : Submodule R M) ≤ N ∧ N.localized (Submonoid.powers r) = ⊤ := by
  obtain ⟨r, hr, hle⟩ := exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hN' le_top
    (P := ⊤) hMN.ge
  refine ⟨r, hr, hle, top_unique ?_⟩
  simpa only [Submodule.localized, localized'_top] using
    (localized'_le_localized'_of_smul_le (Localization (Submonoid.powers r))
      (Submonoid.powers r) (LocalizedModule.mkLinearMap (Submonoid.powers r) M)
      ⟨r, Submonoid.mem_powers r⟩ hle)

/-- If a submodule generates a finite module after quotienting by an ideal, then it generates
after localizing away from an element congruent to `1` modulo that ideal. The returned element
also sends the whole module into the original submodule. -/
@[stacks 00DV "Nakayama localized quotient-submodule generation"]
theorem exists_sub_one_mem_and_localized_eq_top_of_quotient_eq_top
    {I : Ideal R} {N : Submodule R M} [Module.Finite R M]
    (hgen : Submodule.map (I • (⊤ : Submodule R M)).mkQ N = ⊤) :
    ∃ r : R,
      r - 1 ∈ I ∧ r • (⊤ : Submodule R M) ≤ N ∧ N.localized (Submonoid.powers r) = ⊤ := by
  apply exists_sub_one_mem_and_smul_top_le_of_sup_eq_top (N' := ⊤) Module.Finite.fg_top
  simpa only [sup_comm] using (Submodule.map_mkQ_eq_top _ _).mp hgen

/-- If a family generates a finite module modulo an ideal, then its span admits both a
clearing-scalar inclusion and generation after localizing away from an element congruent to `1`
modulo that ideal. -/
@[stacks 00DV "Nakayama localized quotient-span generation"]
theorem exists_sub_one_mem_and_smul_top_le_of_quotient_span_eq_top
    {I : Ideal R} [Module.Finite R M] (s : Set M)
    (hgen : Submodule.span R ((I • (⊤ : Submodule R M)).mkQ '' s) = ⊤) :
    ∃ r : R,
      r - 1 ∈ I ∧ r • (⊤ : Submodule R M) ≤ Submodule.span R s ∧
        (Submodule.span R s).localized (Submonoid.powers r) = ⊤ := by
  apply exists_sub_one_mem_and_localized_eq_top_of_quotient_eq_top
  simpa only [Submodule.map_span] using hgen

/-- If a family generates a finite module modulo an ideal, then its span becomes the whole module
after localizing away from some element congruent to `1` modulo that ideal. -/
@[stacks 00DV "Nakayama localized quotient-span generation projection"]
theorem exists_sub_one_mem_and_localized_eq_top_of_quotient_span_eq_top
    {I : Ideal R} [Module.Finite R M] (s : Set M)
    (hgen : Submodule.span R ((I • (⊤ : Submodule R M)).mkQ '' s) = ⊤) :
    ∃ r : R,
      r - 1 ∈ I ∧ (Submodule.span R s).localized (Submonoid.powers r) = ⊤ := by
  obtain ⟨r, hr, _, hloc⟩ :=
    exists_sub_one_mem_and_smul_top_le_of_quotient_span_eq_top s hgen
  exact ⟨r, hr, hloc⟩

/-- A submodule is the whole module when it generates modulo a finitely generated submodule over
an ideal in the Jacobson radical. -/
@[stacks 00DV "Nakayama generation criterion"]
theorem eq_top_of_sup_eq_top_of_le_jacobson
    (I : Ideal R) (N N' : Submodule R M) (hN' : N'.FG)
    (hNN' : N ⊔ I • N' = ⊤) (hIjac : I ≤ Ring.jacobson R) : N = ⊤ := by
  have hIjac' : I ≤ Ideal.jacobson (⊥ : Ideal R) := by
    simpa only [Ideal.jacobson_bot] using hIjac
  have hN'le : N' ≤ N ⊔ I • N' := by rw [hNN']; exact le_top
  have hN'leN := Submodule.le_of_le_smul_of_le_jacobson_bot hN' hIjac' hN'le
  have hIN : I • N' ≤ N := smul_le_right.trans hN'leN
  exact (sup_eq_left.mpr hIN).symm.trans hNN'

/-- A finite family generates a module when its image modulo an ideal in the Jacobson radical
generates the quotient module. -/
@[stacks 00DV "Nakayama finite generation criterion"]
theorem span_eq_top_of_quotient_span_eq_top_of_le_jacobson
    (I : Ideal R) [Module.Finite R M] (s : Finset M)
    (hgen : Submodule.span R ((I • (⊤ : Submodule R M)).mkQ '' (s : Set M)) = ⊤)
    (hIjac : I ≤ Ring.jacobson R) : Submodule.span R (s : Set M) = ⊤ := by
  apply eq_top_of_sup_eq_top_of_le_jacobson I (Submodule.span R (s : Set M)) ⊤
    Module.Finite.fg_top ?_ hIjac
  have hmap : Submodule.map (I • (⊤ : Submodule R M)).mkQ
      (Submodule.span R (s : Set M)) = ⊤ := by
    simpa only [Submodule.map_span] using hgen
  simpa [sup_comm] using (Submodule.map_mkQ_eq_top _ _).mp hmap

/-- A submodule is the whole module when it generates modulo a nilpotent ideal. -/
@[stacks 00DV "nilpotent Nakayama generation criterion"]
theorem eq_top_of_sup_eq_top_of_isNilpotent
    {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    (I : Ideal R) (N N' : Submodule R M)
    (hNN' : N ⊔ I • N' = ⊤) (hI : IsNilpotent I) : N = ⊤ := by
  apply top_unique
  apply le_of_le_sup_smul_of_isNilpotent I N ⊤ _ hI
  calc
    ⊤ = N ⊔ I • N' := hNN'.symm
    _ ≤ N ⊔ I • ⊤ := sup_le_sup_left (Submodule.smul_mono le_rfl le_top) N

/-- A family generates a module when its image modulo a nilpotent ideal generates the quotient
module. -/
@[stacks 00DV "nilpotent Nakayama generation by a family"]
theorem span_eq_top_of_quotient_span_eq_top_of_isNilpotent
    {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    (I : Ideal R) (s : Set M)
    (hgen : Submodule.span R ((I • (⊤ : Submodule R M)).mkQ '' s) = ⊤)
    (hI : IsNilpotent I) : Submodule.span R s = ⊤ := by
  apply eq_top_of_sup_eq_top_of_isNilpotent I (Submodule.span R s) ⊤ _ hI
  have hmap : Submodule.map (I • (⊤ : Submodule R M)).mkQ (Submodule.span R s) = ⊤ := by
    simpa only [Submodule.map_span] using hgen
  simpa only [sup_comm] using (Submodule.map_mkQ_eq_top _ _).mp hmap

end Submodule
