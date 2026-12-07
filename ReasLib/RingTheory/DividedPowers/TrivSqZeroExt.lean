module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.DividedPowers.DPMorphism

@[expose] public section

universe u v

namespace DividedPowers

namespace TrivSqZeroExt

variable {A : Type u} {M : Type v}
variable [CommRing A] [AddCommGroup M] [Module A M]
variable [Module Aᵐᵒᵖ M] [IsCentralScalar A M]

/-- The ideal in `TrivSqZeroExt A M` whose first coordinate lies in `I`. -/
def ideal (M : Type v) [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M] (I : Ideal A) : Ideal (TrivSqZeroExt A M) :=
  I.comap (TrivSqZeroExt.fstHom A A M).toRingHom

/-- Membership in `ideal M I` is membership of the first coordinate in `I`. -/
theorem mem_ideal_iff (I : Ideal A) (a : TrivSqZeroExt A M) :
    a ∈ ideal M I ↔ a.fst ∈ I := by
  rfl

/-- The predecessor divided power, with index zero interpreted as zero. -/
def dpowPred {I : Ideal A} (gamma : DividedPowers I) (n : ℕ) (x : A) : A :=
  if n = 0 then 0 else gamma.dpow (n - 1) x

/-- The predecessor divided power vanishes at index zero. -/
theorem dpowPred_zero {I : Ideal A} (gamma : DividedPowers I) (x : A) :
    dpowPred gamma 0 x = 0 := by
  simp [dpowPred]

/-- At a successor index, the predecessor is the preceding divided power. -/
theorem dpowPred_succ {I : Ideal A} (gamma : DividedPowers I) (n : ℕ) (x : A) :
    dpowPred gamma (n + 1) x = gamma.dpow n x := by
  simp [dpowPred]

variable {I : Ideal A} (γ : DividedPowers I)

theorem sum_dpow_mul_dpowPred (n : ℕ) (a b : A) (ha : a ∈ I) (hb : b ∈ I) :
    (∑ k ∈ Finset.antidiagonal n, γ.dpow k.1 a * dpowPred γ k.2 b) =
      dpowPred γ n (a + b) := by
  cases n with
  | zero => simp [dpowPred]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [dpowPred_zero, mul_zero, zero_add, dpowPred_succ]
    exact (γ.dpow_add ha hb).symm
theorem sum_dpowPred_mul_dpow (n : ℕ) (a b : A) (ha : a ∈ I) (hb : b ∈ I) :
    (∑ k ∈ Finset.antidiagonal n, dpowPred γ k.1 a * γ.dpow k.2 b) =
      dpowPred γ n (a + b) := by
  cases n with
  | zero => simp [dpowPred]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [dpowPred_zero, zero_mul, zero_add, dpowPred_succ]
    exact (γ.dpow_add ha hb).symm

theorem mul_dpow_pred (m n : ℕ) (a : A) (ha : a ∈ I) :
    γ.dpow m a * dpowPred γ n a + γ.dpow n a * dpowPred γ m a =
      ((m + n).choose m : A) * dpowPred γ (m + n) a := by
  cases m with
  | zero => simp [dpowPred, γ.dpow_zero ha]
  | succ m =>
    cases n with
    | zero => simp [dpowPred, γ.dpow_zero ha]
    | succ n =>
      simp only [dpowPred_succ]
      rw [γ.mul_dpow ha, γ.mul_dpow ha]
      have hsum : m + 1 + (n + 1) = (m + n + 1) + 1 := by omega
      rw [hsum, dpowPred_succ]
      rw [show m + 1 + n = m + n + 1 by omega,
        show n + 1 + m = m + n + 1 by omega]
      rw [← add_mul]
      have hs : (m + n + 1).choose (m + 1) + (m + n + 1).choose (n + 1) =
          (m + n + 1 + 1).choose (m + 1) := by
        have hsym := Nat.choose_symm_add (a := n + 1) (b := m)
        rw [show n + 1 + m = m + n + 1 by omega] at hsym
        rw [hsym, Nat.add_comm, ← Nat.choose_succ_succ']
      have hsc : ((m + n + 1).choose (m + 1) : A) +
          (m + n + 1).choose (n + 1) = (m + n + 1 + 1).choose (m + 1) := by
        simpa using congrArg (fun t : ℕ => (t : A)) hs
      rw [hsc]

/-- The explicit divided powers on the square-zero extension ideal. -/
noncomputable def dividedPowers (M : Type v) [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M] {I : Ideal A} (gamma : DividedPowers I) :
    DividedPowers (ideal M I) := by
  classical
  exact {
    dpow := fun n a =>
      if h : a ∈ ideal M I then
        TrivSqZeroExt.inl (gamma.dpow n a.fst) +
          TrivSqZeroExt.inr (dpowPred gamma n a.fst • a.snd)
      else 0
    dpow_null := by
      intro n a ha
      simp [ha]
    dpow_zero := by
      intro a ha
      simp [ha, dpowPred_zero, gamma.dpow_zero ((mem_ideal_iff I a).mp ha)]
    dpow_one := by
      intro a ha
      obtain ⟨x, z⟩ := a
      have hx : x ∈ I := (mem_ideal_iff I (x, z)).mp ha
      simpa [ha, dpowPred_succ, gamma.dpow_one hx, gamma.dpow_zero hx] using
        (TrivSqZeroExt.inl_fst_add_inr_snd_eq (x, z))
    dpow_mem := by
      intro n a hn ha
      apply (mem_ideal_iff I _).2
      simpa [ha] using gamma.dpow_mem hn ((mem_ideal_iff I a).mp ha)
    dpow_add := by
      intro n x y hx hy
      have hx' := (mem_ideal_iff I x).mp hx
      have hy' := (mem_ideal_iff I y).mp hy
      have hxy : x + y ∈ ideal M I := (ideal M I).add_mem hx hy
      dsimp
      simp only [if_pos hx, if_pos hy, if_pos hxy]
      apply TrivSqZeroExt.ext
      · simp [TrivSqZeroExt.fst_sum, gamma.dpow_add hx' hy']
      · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
          op_smul_eq_smul, smul_add, smul_smul, ← add_smul, Finset.sum_add_distrib]
        rw [← Finset.sum_smul, ← Finset.sum_smul,
          sum_dpow_mul_dpowPred gamma n x.fst y.fst hx' hy']
        have hswap : (∑ k ∈ Finset.antidiagonal n,
            gamma.dpow k.2 y.fst * dpowPred gamma k.1 x.fst) =
              dpowPred gamma n (x.fst + y.fst) := by
          simpa only [mul_comm] using
            sum_dpowPred_mul_dpow gamma n x.fst y.fst hx' hy'
        rw [hswap]
        exact add_comm _ _
    dpow_mul := by sorry
    mul_dpow := by
      intro m n x hx
      have hx' := (mem_ideal_iff I x).mp hx
      dsimp
      simp only [if_pos hx]
      ext
      · simp [dpowPred, gamma.mul_dpow hx']
      · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, add_zero,
          op_smul_eq_smul, smul_smul]
        by_cases hm : m = 0 <;> by_cases hn : n = 0
        · simp [hm, hn, dpowPred, gamma.dpow_zero hx']
        · simp [hm, hn, dpowPred, gamma.dpow_zero hx']
        · simp [hm, hn, dpowPred, gamma.dpow_zero hx']
        · rw [← add_smul]
          simpa [hm, hn] using congrArg (fun c : A => c • x.snd)
              (mul_dpow_pred gamma m n x.fst hx')
    dpow_comp := by sorry
  }

/-- The coordinate formula for the explicit divided powers on `ideal I`. -/
theorem dividedPowers_apply {I : Ideal A} (gamma : DividedPowers I)
    (n : ℕ) (x : A) (hx : x ∈ I) (z : M) :
    dividedPowers M gamma n (TrivSqZeroExt.inl x + TrivSqZeroExt.inr z) =
      TrivSqZeroExt.inl (gamma.dpow n x) +
      TrivSqZeroExt.inr (dpowPred gamma n x • z) := by
  classical
  have h : TrivSqZeroExt.inl x + TrivSqZeroExt.inr z ∈ ideal M I :=
    (mem_ideal_iff I _).2 (by simpa)
  simp only [dividedPowers]
  dsimp
  rw [if_pos h]
  simp

/-- The first-coordinate inclusion is a divided-power morphism. -/
theorem inl_isDPMorphism (M : Type v) [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M] {I : Ideal A} (gamma : DividedPowers I) :
    DividedPowers.IsDPMorphism gamma (dividedPowers M gamma)
      (TrivSqZeroExt.inlHom A M) := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact (mem_ideal_iff I _).2 (by simpa using hx)
  · intro n x hx
    change dividedPowers M gamma n (TrivSqZeroExt.inl x) =
      TrivSqZeroExt.inl (gamma.dpow n x)
    simpa using (dividedPowers_apply (M := M) gamma n x hx 0)

/-- The bundled divided-power morphism carried by the first-coordinate inclusion. -/
noncomputable def inlDPMorphism (M : Type v) [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M] {I : Ideal A} (gamma : DividedPowers I) :
    DividedPowers.DPMorphism gamma (dividedPowers M gamma) :=
  DividedPowers.DPMorphism.mk' (inl_isDPMorphism M gamma)

/-- The underlying ring homomorphism of the bundled inclusion morphism. -/
theorem inlDPMorphism_toRingHom (M : Type v) [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M] {I : Ideal A} (gamma : DividedPowers I) :
    (inlDPMorphism M gamma).toRingHom = TrivSqZeroExt.inlHom A M := by
  rfl

end TrivSqZeroExt

end DividedPowers
