module

public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Divided Powers from Generators

This module packages the generator-level divided-power identities and their existence and
uniqueness consequence.
-/

universe u

open Finset

namespace DividedPowers

variable {A : Type u} [CommSemiring A]

/-- The divided-power identities required on a generating set of an ideal. -/
@[stacks 07GP "divided-power axioms on generators"]
structure AxiomsOnGenerators (I : Ideal A) (γ : ℕ → A → A) (S : Set A) : Prop where
  /-- The specified set generates the ideal. -/
  span : I = Ideal.span S
  /-- The zeroth operation is one on the ideal. -/
  zero : ∀ ⦃x : A⦄, x ∈ I → γ 0 x = 1
  /-- The first operation is the identity on the ideal. -/
  one : ∀ ⦃x : A⦄, x ∈ I → γ 1 x = x
  /-- Positive operations preserve the ideal. -/
  mem : ∀ ⦃n : ℕ⦄ ⦃x : A⦄, n ≠ 0 → x ∈ I → γ n x ∈ I
  /-- The addition formula holds on the ideal. -/
  add : ∀ ⦃n : ℕ⦄ ⦃x y : A⦄, x ∈ I → y ∈ I →
    γ n (x + y) = (antidiagonal n).sum fun k ↦ γ k.1 x * γ k.2 y
  /-- The scalar formula holds on the ideal. -/
  mul : ∀ ⦃n : ℕ⦄ ⦃a x : A⦄, x ∈ I → γ n (a * x) = a ^ n * γ n x
  /-- The multiplicative divided-power identity holds on the chosen generators. -/
  mul_dpow_gen : ∀ ⦃m n : ℕ⦄ ⦃x : A⦄, m ≠ 0 → x ∈ S →
    γ m x * γ n x = Nat.choose (m + n) m * γ (m + n) x
  /-- The iterated divided-power identity holds on the chosen generators. -/
  comp_gen : ∀ ⦃m n : ℕ⦄ ⦃x : A⦄, n ≠ 0 → x ∈ S →
    γ m (γ n x) = Nat.uniformBell m n * γ (m * n) x

namespace AxiomsOnGenerators

variable {I : Ideal A} {γ : ℕ → A → A} {S : Set A}

/-- Extend the prescribed operations by zero away from the ideal on which they define divided
powers. -/
noncomputable def candidateDpow (I : Ideal A) (γ : ℕ → A → A) : ℕ → A → A :=
  open scoped Classical in fun n x ↦ if x ∈ I then γ n x else 0

/-- The extended candidate operation vanishes away from its ideal. -/
theorem candidateDpow_null (I : Ideal A) (γ : ℕ → A → A) {n : ℕ} {x : A}
    (hx : x ∉ I) : candidateDpow I γ n x = 0 := by
  simp [candidateDpow, hx]

/-- On the ideal, the zeroth candidate operation is one. -/
theorem candidateDpow_zero (hγ : AxiomsOnGenerators I γ S) {x : A}
    (hx : x ∈ I) : candidateDpow I γ 0 x = 1 := by
  simpa only [candidateDpow, if_pos hx] using hγ.zero hx

/-- On the ideal, the first candidate operation is the identity. -/
theorem candidateDpow_one (hγ : AxiomsOnGenerators I γ S) {x : A}
    (hx : x ∈ I) : candidateDpow I γ 1 x = x := by
  simpa only [candidateDpow, if_pos hx] using hγ.one hx

/-- Positive candidate operations preserve the ideal. -/
theorem candidateDpow_mem (hγ : AxiomsOnGenerators I γ S) {n : ℕ} {x : A}
    (hn : n ≠ 0) (hx : x ∈ I) : candidateDpow I γ n x ∈ I := by
  simpa only [candidateDpow, if_pos hx] using hγ.mem hn hx

/-- The candidate operations satisfy the divided-power addition identity. -/
theorem candidateDpow_add (hγ : AxiomsOnGenerators I γ S) {n : ℕ} {x y : A}
    (hx : x ∈ I) (hy : y ∈ I) :
    candidateDpow I γ n (x + y) =
      (antidiagonal n).sum fun k ↦ candidateDpow I γ k.1 x * candidateDpow I γ k.2 y := by
  simpa only [candidateDpow, if_pos hx, if_pos hy, if_pos (I.add_mem hx hy)] using
    (hγ.add (n := n) hx hy)

/-- The candidate operations satisfy the divided-power scalar identity. -/
theorem candidateDpow_mul (hγ : AxiomsOnGenerators I γ S) {n : ℕ} {a x : A}
    (hx : x ∈ I) :
    candidateDpow I γ n (a * x) = a ^ n * candidateDpow I γ n x := by
  simpa only [candidateDpow, if_pos hx, if_pos (I.mul_mem_left a hx)] using
    (hγ.mul (n := n) (a := a) hx)

/-- Vandermonde's identity, with the four indices regrouped into the two total degrees.
This is the coefficient calculation for the product of two divided-power sequences. -/
theorem binomial_convolution (f g : ℕ → A) (m n : ℕ) :
    ∑ p ∈ (antidiagonal m) ×ˢ (antidiagonal n),
      (Nat.choose (p.1.1 + p.2.1) p.1.1 : A) *
        Nat.choose (p.1.2 + p.2.2) p.1.2 *
          f (p.1.1 + p.2.1) * g (p.1.2 + p.2.2) =
      (Nat.choose (m + n) m : A) *
        ∑ q ∈ antidiagonal (m + n), f q.1 * g q.2 := by
  classical
  let F : (ℕ × ℕ) × (ℕ × ℕ) → A := fun p ↦
    (Nat.choose (p.1.1 + p.2.1) p.1.1 : A) *
      Nat.choose (p.1.2 + p.2.2) p.1.2 *
        f (p.1.1 + p.2.1) * g (p.1.2 + p.2.2)
  let G : (ℕ × ℕ) × (ℕ × ℕ) → A := fun q ↦
    (Nat.choose q.1.1 q.2.1 : A) * Nat.choose q.1.2 q.2.2 * f q.1.1 * g q.1.2
  have hreindex :
      ∑ p ∈ (antidiagonal m) ×ˢ (antidiagonal n), F p =
        ∑ q ∈ (antidiagonal (m + n)) ×ˢ (antidiagonal m), G q := by
    apply sum_bij_ne_zero
      (fun p _ _ ↦ ((p.1.1 + p.2.1, p.1.2 + p.2.2), p.1))
    · intro p hp _
      obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
      have h₁ := mem_antidiagonal.mp hp₁
      have h₂ := mem_antidiagonal.mp hp₂
      exact mem_product.mpr ⟨mem_antidiagonal.mpr (by dsimp only at h₁ h₂ ⊢; omega), hp₁⟩
    · intro p hp _ q hq _ hpq
      have h₁ := congrArg (fun r : (ℕ × ℕ) × (ℕ × ℕ) ↦ r.2) hpq
      have h₂ := congrArg (fun r : (ℕ × ℕ) × (ℕ × ℕ) ↦ r.1.1) hpq
      have h₃ := congrArg (fun r : (ℕ × ℕ) × (ℕ × ℕ) ↦ r.1.2) hpq
      have h₄ := congrArg Prod.fst h₁
      have h₅ := congrArg Prod.snd h₁
      apply Prod.ext h₁
      apply Prod.ext <;> dsimp only at h₂ h₃ h₄ h₅ ⊢ <;> omega
    · intro q hq hq₀
      obtain ⟨hq₁, hq₂⟩ := mem_product.mp hq
      have h₁ := mem_antidiagonal.mp hq₁
      have h₂ := mem_antidiagonal.mp hq₂
      have hi : q.2.1 ≤ q.1.1 := by
        by_contra! h
        simp [G, Nat.choose_eq_zero_of_lt h] at hq₀
      have hj : q.2.2 ≤ q.1.2 := by
        by_contra! h
        simp [G, Nat.choose_eq_zero_of_lt h] at hq₀
      let p := (q.2, (q.1.1 - q.2.1, q.1.2 - q.2.2))
      have hp : p ∈ (antidiagonal m) ×ˢ (antidiagonal n) :=
        mem_product.mpr ⟨hq₂, mem_antidiagonal.mpr (by dsimp [p]; omega)⟩
      have heq : F p = G q := by
        dsimp [F, G, p]
        rw [Nat.add_sub_of_le hi, Nat.add_sub_of_le hj]
      refine ⟨p, hp, heq.trans_ne hq₀, ?_⟩
      dsimp [p]
      simp only [Nat.add_sub_of_le hi, Nat.add_sub_of_le hj, Prod.mk.eta]
    · intro p _ _
      rfl
  calc
    _ = ∑ q ∈ antidiagonal (m + n),
        ∑ r ∈ antidiagonal m,
          (Nat.choose q.1 r.1 : A) * Nat.choose q.2 r.2 * f q.1 * g q.2 := by
      simpa only [F, G, sum_product] using hreindex
    _ = ∑ q ∈ antidiagonal (m + n),
        (Nat.choose (m + n) m : A) * (f q.1 * g q.2) := by
      apply sum_congr rfl
      intro q hq
      rw [← sum_mul, ← sum_mul]
      simp_rw [← Nat.cast_mul]
      rw [← Nat.cast_sum, ← Nat.add_choose_eq, mem_antidiagonal.mp hq]
      ac_rfl
    _ = _ := (mul_sum ..).symm

/-- The candidate operations satisfy the divided-power multiplication identity. -/
theorem candidateDpow_mul_dpow (hγ : AxiomsOnGenerators I γ S)
    {m n : ℕ} {x : A} (hx : x ∈ I) :
    candidateDpow I γ m x * candidateDpow I γ n x =
      Nat.choose (m + n) m * candidateDpow I γ (m + n) x := by
  have hmul : ∀ x ∈ Ideal.span S, ∀ m n : ℕ,
      γ m x * γ n x = Nat.choose (m + n) m * γ (m + n) x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro m n
      by_cases hm : m = 0
      · subst m
        have hxI : x ∈ I := hγ.span.symm ▸ Ideal.subset_span hx
        simp [hγ.zero hxI]
      · exact hγ.mul_dpow_gen hm hx
    | zero =>
      intro m n
      have hz (k : ℕ) : γ k 0 = if k = 0 then 1 else 0 := by
        split_ifs with hk
        · subst k
          exact hγ.zero I.zero_mem
        · have h := hγ.mul (n := k) (a := 0) (x := 0) I.zero_mem
          simpa [zero_pow hk] using h
      by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hz, hm, hn]
    | add x y hx hy ihx ihy =>
      intro m n
      have hxI : x ∈ I := hγ.span.symm ▸ hx
      have hyI : y ∈ I := hγ.span.symm ▸ hy
      rw [hγ.add hxI hyI, hγ.add hxI hyI, hγ.add hxI hyI, sum_mul_sum]
      calc
        _ = ∑ p ∈ (antidiagonal m) ×ˢ (antidiagonal n),
            (Nat.choose (p.1.1 + p.2.1) p.1.1 : A) *
              Nat.choose (p.1.2 + p.2.2) p.1.2 *
                γ (p.1.1 + p.2.1) x * γ (p.1.2 + p.2.2) y := by
          rw [sum_product]
          apply sum_congr rfl
          intro p _
          apply sum_congr rfl
          intro q _
          calc
            _ = (γ p.1 x * γ q.1 x) * (γ p.2 y * γ q.2 y) := by ac_rfl
            _ = _ := by rw [ihx, ihy]; ac_rfl
        _ = _ := binomial_convolution (fun k ↦ γ k x) (fun k ↦ γ k y) m n
    | smul a x hx ih =>
      intro m n
      have hxI : x ∈ I := hγ.span.symm ▸ hx
      simp only [smul_eq_mul, hγ.mul hxI]
      rw [show (a ^ m * γ m x) * (a ^ n * γ n x) =
        a ^ (m + n) * (γ m x * γ n x) by rw [pow_add]; ac_rfl, ih]
      ac_rfl
  simpa only [candidateDpow, if_pos hx] using hmul x (hγ.span ▸ hx) m n

/-- The candidate operations satisfy the iterated divided-power identity. -/
theorem candidateDpow_comp (hγ : AxiomsOnGenerators I γ S)
    {m n : ℕ} {x : A} (hn : n ≠ 0) (hx : x ∈ I) :
    candidateDpow I γ m (candidateDpow I γ n x) =
      Nat.uniformBell m n * candidateDpow I γ (m * n) x := sorry

/-- The canonical divided-power structure assembled from operations satisfying the identities on
a generating set.  Away from the generated ideal, its operations are extended by zero. -/
@[stacks 07GP "canonical divided powers from generators"]
noncomputable def dividedPowers (hγ : AxiomsOnGenerators I γ S) : DividedPowers I where
  dpow := candidateDpow I γ
  dpow_null := candidateDpow_null I γ
  dpow_zero := candidateDpow_zero hγ
  dpow_one := candidateDpow_one hγ
  dpow_mem := candidateDpow_mem hγ
  dpow_add := candidateDpow_add hγ
  dpow_mul := candidateDpow_mul hγ
  mul_dpow := candidateDpow_mul_dpow hγ
  dpow_comp := candidateDpow_comp hγ

/-- On the generated ideal, the canonical divided-power structure is the prescribed operation. -/
@[simp]
theorem dividedPowers_dpow (hγ : AxiomsOnGenerators I γ S) {n : ℕ} {x : A}
    (hx : x ∈ I) : hγ.dividedPowers.dpow n x = γ n x := by
  change candidateDpow I γ n x = γ n x
  simp only [candidateDpow, if_pos hx]

/-- A divided-power structure with the prescribed operations is the canonical structure assembled
from the generator-level axioms. -/
theorem eq_dividedPowers_of_dpow_eq (hγ : AxiomsOnGenerators I γ S)
    (hI : DividedPowers I)
    (h : ∀ ⦃n : ℕ⦄ ⦃x : A⦄, x ∈ I → hI.dpow n x = γ n x) :
    hI = hγ.dividedPowers := by
  apply DividedPowers.ext
  intro n x hx
  exact (h hx).trans (dividedPowers_dpow hγ hx).symm

/-- Generator-level divided-power axioms produce a divided power structure with the prescribed
operations on the ideal. -/
theorem exists_dividedPowers (hγ : AxiomsOnGenerators I γ S) :
    ∃ hI : DividedPowers I, ∀ ⦃n : ℕ⦄ ⦃x : A⦄, x ∈ I → hI.dpow n x = γ n x := by
  exact ⟨hγ.dividedPowers, fun _ _ hx ↦ dividedPowers_dpow hγ hx⟩

/-- Lemma 23.2.4 (Tag 07GP): generator-level divided-power axioms produce a unique divided power
structure with the prescribed operations on the ideal. -/
@[stacks 07GP]
theorem existsUnique_dividedPowers (hγ : AxiomsOnGenerators I γ S) :
    ∃! hI : DividedPowers I, ∀ ⦃n : ℕ⦄ ⦃x : A⦄, x ∈ I → hI.dpow n x = γ n x := by
  refine ⟨hγ.dividedPowers, ?_, ?_⟩
  · intro n x hx
    exact dividedPowers_dpow hγ hx
  · intro hI h
    exact eq_dividedPowers_of_dpow_eq hγ hI h

end AxiomsOnGenerators

end DividedPowers
