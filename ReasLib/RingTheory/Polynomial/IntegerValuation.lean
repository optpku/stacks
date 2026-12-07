module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public section

noncomputable section

open Polynomial

universe u

namespace Polynomial

variable {k : Type u} [Field k]

/-- An integer-valued additive valuation on `k[X]`: multiplicative on nonzero
products, nonarchimedean on nonzero sums, and trivial on nonzero constants. -/
class IsIntegerValuation (ν : k[X] → ℤ) : Prop where
  /-- Multiplicativity on nonzero polynomials. -/
  map_mul : ∀ ⦃f g : k[X]⦄, f ≠ 0 → g ≠ 0 → ν (f * g) = ν f + ν g
  /-- The nonarchimedean inequality on nonzero sums. -/
  map_add : ∀ ⦃f g : k[X]⦄, f ≠ 0 → g ≠ 0 → f + g ≠ 0 → min (ν f) (ν g) ≤ ν (f + g)
  /-- Nonzero constants have value `0`. -/
  map_C : ∀ ⦃c : k⦄, c ≠ 0 → ν (C c) = 0

/-- An integer valuation is characterized by multiplicativity, the nonarchimedean
inequality, and triviality on nonzero constants. -/
theorem isIntegerValuation_iff (ν : k[X] → ℤ) :
    IsIntegerValuation ν ↔
      (∀ ⦃f g : k[X]⦄, f ≠ 0 → g ≠ 0 → ν (f * g) = ν f + ν g) ∧
        (∀ ⦃f g : k[X]⦄, f ≠ 0 → g ≠ 0 → f + g ≠ 0 → min (ν f) (ν g) ≤ ν (f + g)) ∧
          (∀ ⦃c : k⦄, c ≠ 0 → ν (C c) = 0) := by
  constructor
  · intro h
    exact ⟨h.map_mul, h.map_add, h.map_C⟩
  · rintro ⟨hmul, hadd, hC⟩
    exact ⟨hmul, hadd, hC⟩

namespace IsIntegerValuation

variable (ν : k[X] → ℤ) [IsIntegerValuation ν]

/-- The unit polynomial has value `0`. -/
theorem map_one : ν 1 = 0 := by
  simpa using (map_C (ν := ν) (one_ne_zero : (1 : k) ≠ 0))

/-- Integer valuations are even: `ν (-f) = ν f` for `f ≠ 0`. -/
theorem map_neg {f : k[X]} (hf : f ≠ 0) : ν (-f) = ν f := by
  have h := map_mul (ν := ν) (C_ne_zero.mpr (neg_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0))) hf
  rw [map_C (ν := ν) (neg_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0))] at h
  simpa using h

/-- Powers of a nonzero polynomial have the expected integer value. -/
theorem map_pow {f : k[X]} (hf : f ≠ 0) (i : ℕ) : ν (f ^ i) = (i : ℤ) * ν f := by
  induction i with
  | zero => simp [map_one]
  | succ i ih =>
    rw [pow_succ, map_mul (ν := ν) (pow_ne_zero i hf) hf, ih]
    simp [Nat.cast_add, add_mul]

/-- The extension of an integer-valued function sends zero to `⊤` and a nonzero
polynomial `f` to `(ν f : WithTop ℤ)`, independently of `ν 0`. -/
def extend : k[X] → WithTop ℤ :=
  fun f ↦
    match Classical.propDecidable (f = 0) with
    | .isTrue _ => ⊤
    | .isFalse _ => (ν f : WithTop ℤ)

/-- The extended integer valuation sends zero to `⊤`. -/
theorem extend_zero : extend ν 0 = ⊤ := by
  unfold extend
  cases Classical.propDecidable ((0 : k[X]) = 0) with
  | isTrue h => rfl
  | isFalse h => exact (h rfl).elim

/-- The extension agrees with the original function away from zero. -/
theorem extend_of_ne_zero {f : k[X]} (hf : f ≠ 0) : extend ν f = (ν f : WithTop ℤ) := by
  unfold extend
  cases Classical.propDecidable (f = 0) with
  | isTrue h => exact (hf h).elim
  | isFalse h => rfl

/-- The extended integer valuation sends one to zero. -/
theorem extend_one : extend ν 1 = 0 := by
  rw [extend_of_ne_zero ν one_ne_zero, map_one ν]
  rfl

/-- The extended integer valuation satisfies the nonarchimedean inequality
without nonzero restrictions. -/
theorem extend_add (f g : k[X]) :
    min (extend ν f) (extend ν g) ≤ extend ν (f + g) := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  by_cases hfg : f + g = 0
  · simp [hfg, extend_zero]
  rw [extend_of_ne_zero ν hf, extend_of_ne_zero ν hg, extend_of_ne_zero ν hfg]
  exact_mod_cast map_add (ν := ν) hf hg hfg

/-- The extended integer valuation is additive on products without nonzero
restrictions. -/
theorem extend_mul (f g : k[X]) :
    extend ν (f * g) = extend ν f + extend ν g := by
  by_cases hf : f = 0
  · simp [hf, extend_zero]
  by_cases hg : g = 0
  · simp [hg, extend_zero]
  rw [extend_of_ne_zero ν hf, extend_of_ne_zero ν hg,
    extend_of_ne_zero ν (mul_ne_zero hf hg), map_mul (ν := ν) hf hg, WithTop.coe_add]

end IsIntegerValuation

/-- The zero map on `k[X]`, i.e. the trivial integer valuation. -/
def trivialValuation : k[X] → ℤ := fun _ ↦ 0

/-- The trivial valuation sends every polynomial to `0`. -/
theorem trivialValuation_apply (f : k[X]) : trivialValuation f = 0 := rfl

/-- The zero map is an integer valuation. -/
instance instIsIntegerValuation_trivialValuation : IsIntegerValuation (trivialValuation : k[X] → ℤ) :=
  ⟨by intros; simp [trivialValuation], by intros; simp [trivialValuation], by intros; rfl⟩

/-- The scaled negative-degree map `f ↦ -n * natDegree f`, including the zero
map at `n = 0`. -/
def scaledNegDegree (n : ℕ) : k[X] → ℤ :=
  fun f ↦ -(n : ℤ) * f.natDegree

/-- The scaled negative-degree map evaluates to `-n * natDegree f`. -/
theorem scaledNegDegree_apply (n : ℕ) (f : k[X]) :
    scaledNegDegree n f = -(n : ℤ) * f.natDegree := rfl

/-- Every scaled negative-degree map is an integer valuation. -/
instance instIsIntegerValuation_scaledNegDegree (n : ℕ) :
    IsIntegerValuation (scaledNegDegree n : k[X] → ℤ) := by
  constructor
  · intro f g hf hg
    simp [scaledNegDegree, natDegree_mul hf hg, mul_add]
  · intro f g _ _ _
    have hdeg := natDegree_add_le f g
    have hn : -(n : ℤ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
    change min (-(n : ℤ) * (f.natDegree : ℤ)) (-(n : ℤ) * (g.natDegree : ℤ)) ≤
      -(n : ℤ) * ((f + g).natDegree : ℤ)
    rcases le_total f.natDegree g.natDegree with h | h
    · apply (min_le_right _ _).trans
      apply mul_le_mul_of_nonpos_left _ hn
      exact_mod_cast (hdeg.trans (max_eq_right h).le)
    · apply (min_le_left _ _).trans
      apply mul_le_mul_of_nonpos_left _ hn
      exact_mod_cast (hdeg.trans (max_eq_left h).le)
  · intro c _
    simp [scaledNegDegree]

/-- The scaled prime-multiplicity map `f ↦ n * multiplicity p f`. -/
def scaledMultiplicity (p : k[X]) (n : ℕ) : k[X] → ℤ :=
  fun f ↦ n * (multiplicity p f : ℤ)

/-- The scaled multiplicity map evaluates to `n * multiplicity p f`. -/
theorem scaledMultiplicity_apply (p : k[X]) (n : ℕ) (f : k[X]) :
    scaledMultiplicity p n f = n * (multiplicity p f : ℤ) := rfl

/-- A multiple of the `p`-adic multiplicity is an integer valuation when `p` is
prime. -/
instance instIsIntegerValuation_scaledMultiplicity (p : k[X]) (n : ℕ) [Fact (Prime p)] :
    IsIntegerValuation (scaledMultiplicity p n) := by
  have hp : Prime p := Fact.out
  constructor
  · intro f g hf hg
    simp [scaledMultiplicity, multiplicity_mul hp (.of_prime_left hp (mul_ne_zero hf hg)),
      mul_add]
  · intro f g hf hg hfg
    have hb : min (multiplicity p f) (multiplicity p g) ≤ multiplicity p (f + g) := by
      apply (FiniteMultiplicity.of_prime_left hp hfg).le_multiplicity_of_pow_dvd
      exact dvd_add
        (pow_dvd_of_le_multiplicity (min_le_left _ _))
        (pow_dvd_of_le_multiplicity (min_le_right _ _))
    change min ((n : ℤ) * (multiplicity p f : ℤ))
      ((n : ℤ) * (multiplicity p g : ℤ)) ≤ (n : ℤ) * (multiplicity p (f + g) : ℤ)
    rw [← mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    exact_mod_cast hb
  · intro c hc
    simp [scaledMultiplicity, multiplicity_of_isUnit_right hp.not_unit
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))]

/-- The `WithTop ℤ`-valued additive valuation extending `ν` on nonzero polynomials
and sending zero to `⊤`. -/
def toAddValuation (ν : k[X] → ℤ) [IsIntegerValuation ν] : AddValuation k[X] (WithTop ℤ) :=
  AddValuation.of (IsIntegerValuation.extend ν)
    (IsIntegerValuation.extend_zero ν) (IsIntegerValuation.extend_one ν)
    (IsIntegerValuation.extend_add ν) (IsIntegerValuation.extend_mul ν)

/-- On nonzero polynomials, `toAddValuation ν` agrees with `ν`. -/
theorem toAddValuation_apply_of_ne_zero (ν : k[X] → ℤ) [IsIntegerValuation ν]
    {f : k[X]} (hf : f ≠ 0) : toAddValuation ν f = (ν f : WithTop ℤ) := by
  exact IsIntegerValuation.extend_of_ne_zero ν hf

/-- The extended additive valuation sends `0` to `⊤`. -/
theorem toAddValuation_apply_zero (ν : k[X] → ℤ) [IsIntegerValuation ν] :
    toAddValuation ν 0 = ⊤ := (toAddValuation ν).map_zero

/-- A nonzero monomial has its degree times the value of `X`. -/
theorem toAddValuation_monomial (ν : k[X] → ℤ) [IsIntegerValuation ν]
    (i : ℕ) {c : k} (hc : c ≠ 0) :
    toAddValuation ν (monomial i c) = ((i : ℤ) * ν X : ℤ) := by
  rw [toAddValuation_apply_of_ne_zero ν (by simpa using hc : monomial i c ≠ 0)]
  congr 1
  rw [← C_mul_X_pow_eq_monomial,
    IsIntegerValuation.map_mul (ν := ν) (C_ne_zero.mpr hc) (pow_ne_zero i X_ne_zero),
    IsIntegerValuation.map_C (ν := ν) hc, IsIntegerValuation.map_pow ν X_ne_zero, zero_add]

/-- If `f`, `g`, and `f + g` are nonzero and `ν f ≠ ν g`, then the value of the
sum is the minimum of the summands' values. -/
theorem map_add_eq_min (ν : k[X] → ℤ) [IsIntegerValuation ν] {f g : k[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) (hne : ν f ≠ ν g) :
    ν (f + g) = min (ν f) (ν g) := by
  have hlo := IsIntegerValuation.map_add (ν := ν) hf hg hfg
  have hleft := IsIntegerValuation.map_add (ν := ν) hfg (neg_ne_zero.mpr hg)
    (show f + g + -g ≠ 0 by simpa using hf)
  have hright := IsIntegerValuation.map_add (ν := ν) hfg (neg_ne_zero.mpr hf)
    (show f + g + -f ≠ 0 by simpa using hg)
  rw [IsIntegerValuation.map_neg ν hg] at hleft
  rw [IsIntegerValuation.map_neg ν hf] at hright
  simp only [add_neg_cancel_right] at hleft
  have hcancel : f + g + -f = g := by simp [add_comm, add_left_comm]
  rw [hcancel] at hright
  omega

/-- The Gauss lower bound for `ν` at a nonzero polynomial: the infimum of
`i * ν X` over the support of `f`. -/
def gaussMin (ν : k[X] → ℤ) {f : k[X]} (hf : f ≠ 0) : ℤ :=
  f.support.inf' (support_nonempty.mpr hf) fun i ↦ (i : ℤ) * ν X

/-- The Gauss minimum equals the infimum of `i * ν X` over the support. -/
theorem gaussMin_def (ν : k[X] → ℤ) {f : k[X]} (hf : f ≠ 0) :
    gaussMin ν hf = f.support.inf' (support_nonempty.mpr hf) fun i ↦ (i : ℤ) * ν X := rfl

/-- The value of a nonzero polynomial is at least the minimum of `i * ν X` over
the degrees of its nonzero coefficients. -/
theorem gauss_le (ν : k[X] → ℤ) [IsIntegerValuation ν] {f : k[X]} (hf : f ≠ 0) :
    gaussMin ν hf ≤ ν f := by
  have hb : (gaussMin ν hf : WithTop ℤ) ≤ toAddValuation ν f := by
    conv_rhs => rw [← sum_monomial_eq f, sum_def]
    apply AddValuation.map_le_sum
    intro i hi
    rw [toAddValuation_monomial ν i (mem_support_iff.mp hi)]
    exact WithTop.coe_le_coe.mpr (Finset.inf'_le _ hi)
  rw [toAddValuation_apply_of_ne_zero ν hf] at hb
  exact WithTop.coe_le_coe.mp hb

/-- Equality holds in the Gauss lower bound if and only if either `ν X ≠ 0`
(so the infimum is attained at a unique degree) or else `ν f = 0`. -/
theorem gauss_eq_iff (ν : k[X] → ℤ) [IsIntegerValuation ν] {f : k[X]} (hf : f ≠ 0) :
    ν f = gaussMin ν hf ↔ ν X ≠ 0 ∨ ν f = 0 := by
  classical
  by_cases hX : ν X = 0
  · simp [gaussMin, hX]
  constructor
  · intro _
    exact Or.inl hX
  · intro _
    obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf' (support_nonempty.mpr hf)
      (fun i ↦ (i : ℤ) * ν X)
    have hsum := Valuation.map_sum_eq_of_lt (toAddValuation ν).toValuation hj
      (show ∀ i ∈ f.support \ {j},
          (toAddValuation ν).toValuation (monomial i (f.coeff i)) <
            (toAddValuation ν).toValuation (monomial j (f.coeff j)) from by
        intro i hi
        have hi' := Finset.mem_sdiff.mp hi
        have hij : i ≠ j := by simpa using hi'.2
        change toAddValuation ν (monomial j (f.coeff j)) <
          toAddValuation ν (monomial i (f.coeff i))
        rw [toAddValuation_monomial ν j (mem_support_iff.mp hj),
          toAddValuation_monomial ν i (mem_support_iff.mp hi'.1)]
        apply WithTop.coe_lt_coe.mpr
        apply lt_of_le_of_ne
        · rw [← hmin]
          exact Finset.inf'_le _ hi'.1
        · intro heq
          have hji : j = i := by exact_mod_cast (mul_right_cancel₀ hX heq)
          exact hij hji.symm)
    change toAddValuation ν (∑ i ∈ f.support, monomial i (f.coeff i)) =
      toAddValuation ν (monomial j (f.coeff j)) at hsum
    rw [← sum_def, sum_monomial_eq, toAddValuation_apply_of_ne_zero ν hf,
      toAddValuation_monomial ν j (mem_support_iff.mp hj)] at hsum
    exact (WithTop.coe_eq_coe.mp hsum).trans hmin.symm

/-- `ν` attains a negative value on a nonzero polynomial if and only if `ν X < 0`. -/
theorem exists_neg_iff_neg_X (ν : k[X] → ℤ) [IsIntegerValuation ν] :
    (∃ f : k[X], f ≠ 0 ∧ ν f < 0) ↔ ν X < 0 := by
  constructor
  · rintro ⟨f, hf, hneg⟩
    by_contra hX
    have hmin : 0 ≤ gaussMin ν hf := by
      apply Finset.le_inf'
      intro i _
      exact mul_nonneg (Nat.cast_nonneg i) (le_of_not_gt hX)
    exact (not_lt_of_ge (hmin.trans (gauss_le ν hf))) hneg
  · intro hX
    exact ⟨X, X_ne_zero, hX⟩

/-- An integer valuation attaining a negative value agrees with negative degree
scaled by `(-(ν X)).toNat` on every nonzero polynomial. -/
theorem eq_scaledNegDegree_of_exists_neg (ν : k[X] → ℤ) [IsIntegerValuation ν]
    (hneg : ∃ f : k[X], f ≠ 0 ∧ ν f < 0) {g : k[X]} (hg : g ≠ 0) :
    ν g = scaledNegDegree (-(ν X)).toNat g := by
  have hX := (exists_neg_iff_neg_X ν).mp hneg
  have heq := (gauss_eq_iff ν hg).mpr (Or.inl hX.ne)
  have hmin : gaussMin ν hg = (g.natDegree : ℤ) * ν X := by
    apply le_antisymm
    · exact Finset.inf'_le _ (natDegree_mem_support_of_nonzero hg)
    · apply Finset.le_inf'
      intro i hi
      apply mul_le_mul_of_nonpos_right _ hX.le
      exact_mod_cast le_natDegree_of_mem_supp i hi
  rw [heq, hmin, scaledNegDegree, Int.toNat_of_nonneg (neg_nonneg.mpr hX.le), neg_neg]
  exact mul_comm _ _

/-- If `ν X ≥ 0`, then `ν` is nonnegative on every nonzero polynomial. -/
theorem nonneg_of_nonneg_X (ν : k[X] → ℤ) [IsIntegerValuation ν] (hX : 0 ≤ ν X)
    {f : k[X]} (hf : f ≠ 0) : 0 ≤ ν f := by
  apply le_trans _ (gauss_le ν hf)
  apply Finset.le_inf'
  intro i _
  exact mul_nonneg (Nat.cast_nonneg i) hX

namespace IsIntegerValuation

variable (ν : k[X] → ℤ) [IsIntegerValuation ν]

/-- Zero belongs to the union of zero and the strictly positive valuation locus. -/
theorem strictPos_zero : (0 : k[X]) = 0 ∨ 0 < ν 0 := Or.inl rfl

/-- The union of zero and the strictly positive valuation locus is closed under
addition. -/
theorem strictPos_add {f g : k[X]} (hf : f = 0 ∨ 0 < ν f) (hg : g = 0 ∨ 0 < ν g) :
    f + g = 0 ∨ 0 < ν (f + g) := by
  by_cases hf0 : f = 0
  · simpa [hf0] using hg
  by_cases hg0 : g = 0
  · simpa [hg0] using hf
  by_cases hfg : f + g = 0
  · exact Or.inl hfg
  exact Or.inr ((lt_min ((hf.resolve_left hf0)) (hg.resolve_left hg0)).trans_le
    (map_add (ν := ν) hf0 hg0 hfg))

/-- When `ν X ≥ 0`, the union of zero and the strictly positive valuation locus
is closed under multiplication by any polynomial. -/
theorem strictPos_smul (hX : 0 ≤ ν X) (r : k[X]) {f : k[X]} (hf : f = 0 ∨ 0 < ν f) :
    r • f = 0 ∨ 0 < ν (r • f) := by
  by_cases hr : r = 0
  · simp [hr]
  by_cases hf0 : f = 0
  · simp [hf0]
  right
  rw [smul_eq_mul, map_mul (ν := ν) hr hf0]
  exact add_pos_of_nonneg_of_pos (nonneg_of_nonneg_X ν hX hr) (hf.resolve_left hf0)

end IsIntegerValuation

/-- The set `{f | f = 0 ∨ 0 < ν f}`, as an ideal of `k[X]` when `ν X ≥ 0`. -/
def strictPosIdeal (ν : k[X] → ℤ) [IsIntegerValuation ν] (hX : 0 ≤ ν X) : Ideal k[X] where
  carrier := {f | f = 0 ∨ 0 < ν f}
  add_mem' := IsIntegerValuation.strictPos_add ν
  zero_mem' := IsIntegerValuation.strictPos_zero ν
  smul_mem' := fun r _ hf ↦ IsIntegerValuation.strictPos_smul ν hX r hf

/-- Membership in `strictPosIdeal ν hX` means being zero or having strictly
positive valuation. -/
theorem mem_strictPosIdeal_iff (ν : k[X] → ℤ) [IsIntegerValuation ν] (hX : 0 ≤ ν X)
    {f : k[X]} : f ∈ strictPosIdeal ν hX ↔ f = 0 ∨ 0 < ν f := Iff.rfl

namespace strictPosIdeal

/-- If `ν X ≥ 0`, the ideal of zero and strictly positive valuation polynomials
is prime. -/
theorem isPrime (ν : k[X] → ℤ) [IsIntegerValuation ν] (hX : 0 ≤ ν X) :
    (strictPosIdeal ν hX).IsPrime := by
  constructor
  · intro htop
    have hmem : (1 : k[X]) ∈ strictPosIdeal ν hX := by rw [htop]; trivial
    simpa [mem_strictPosIdeal_iff, IsIntegerValuation.map_one ν] using hmem
  · intro f g hfg
    change (f = 0 ∨ 0 < ν f) ∨ (g = 0 ∨ 0 < ν g)
    rcases (mem_strictPosIdeal_iff ν hX).mp hfg with hz | hpos
    · rcases mul_eq_zero.mp hz with hf | hg
      · exact Or.inl (Or.inl hf)
      · exact Or.inr (Or.inl hg)
    · by_cases hf : f = 0
      · exact Or.inl (Or.inl hf)
      by_cases hg : g = 0
      · exact Or.inr (Or.inl hg)
      rw [IsIntegerValuation.map_mul (ν := ν) hf hg] at hpos
      by_cases h : 0 < ν f
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr (by omega))

end strictPosIdeal

/-- Every integer valuation trivial on constants is either a scaled negative
degree, including scale zero, or a strictly positive scaled prime multiplicity
on nonzero polynomials. -/
theorem eq_scaledNegDegree_or_scaledMultiplicity (ν : k[X] → ℤ) [IsIntegerValuation ν] :
    (∃ n : ℕ, ∀ f : k[X], f ≠ 0 → ν f = scaledNegDegree n f) ∨
      ∃ p : k[X], ∃ n : ℕ, Prime p ∧ 0 < n ∧
        ∀ f : k[X], f ≠ 0 → ν f = scaledMultiplicity p n f := by
  classical
  by_cases hneg : ∃ f : k[X], f ≠ 0 ∧ ν f < 0
  · exact Or.inl ⟨(-(ν X)).toNat, fun _ hf ↦ eq_scaledNegDegree_of_exists_neg ν hneg hf⟩
  have hX : 0 ≤ ν X := le_of_not_gt (fun h ↦ hneg ⟨X, X_ne_zero, h⟩)
  by_cases hzero : ∀ f : k[X], f ≠ 0 → ν f = 0
  · left
    exact ⟨0, fun f hf ↦ by simpa [scaledNegDegree] using hzero f hf⟩
  let I := strictPosIdeal ν hX
  have hI : I ≠ ⊥ := by
    push Not at hzero
    obtain ⟨f, hf, hval⟩ := hzero
    have hpos : 0 < ν f := lt_of_le_of_ne (nonneg_of_nonneg_X ν hX hf) hval.symm
    intro hbot
    have hfmem : f ∈ I := Or.inr hpos
    have : f = 0 := by simpa [hbot] using hfmem
    exact hf this
  letI : I.IsPrime := strictPosIdeal.isPrime ν hX
  let p := Submodule.IsPrincipal.generator I
  have hp : Prime p := Submodule.IsPrincipal.prime_generator_of_isPrime I hI
  have hpval : 0 < ν p :=
    ((mem_strictPosIdeal_iff ν hX).mp (Submodule.IsPrincipal.generator_mem I)).resolve_left
      hp.ne_zero
  right
  refine ⟨p, (ν p).toNat, hp, by omega, ?_⟩
  intro f hf
  obtain ⟨c, hfc, hc⟩ :=
    (FiniteMultiplicity.of_prime_left hp hf).exists_eq_pow_mul_and_not_dvd
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hfc
    exact hf hfc
  have hcval : ν c = 0 := by
    have hnonneg := nonneg_of_nonneg_X ν hX hc0
    have hnpos : ¬0 < ν c := by
      intro hpos
      exact hc ((Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (Or.inr hpos))
    omega
  calc
    ν f = (multiplicity p f : ℤ) * ν p := by
      conv_lhs => rw [hfc]
      rw [IsIntegerValuation.map_mul (ν := ν) (pow_ne_zero _ hp.ne_zero) hc0,
        IsIntegerValuation.map_pow ν hp.ne_zero, hcval, add_zero]
    _ = scaledMultiplicity p (ν p).toNat f := by
      simp [scaledMultiplicity, Int.toNat_of_nonneg hpval.le, mul_comm]

/-- The natural-number scale of a negative-degree model is unique. -/
theorem scaledNegDegree_scale_unique {n m : ℕ}
    (h : ∀ f : k[X], f ≠ 0 → scaledNegDegree n f = scaledNegDegree m f) : n = m := by
  have hx := h X X_ne_zero
  simpa [scaledNegDegree] using hx

/-- The natural-number scale of a strictly positive multiplicity model is unique. -/
theorem scaledMultiplicity_scale_unique {p q : k[X]} {n m : ℕ}
    (hp : Prime p) (hq : Prime q) (hn : 0 < n) (hm : 0 < m)
    (h : ∀ f : k[X], f ≠ 0 → scaledMultiplicity p n f = scaledMultiplicity q m f) :
    n = m := by
  have hpq : p ∣ q := by
    have hqval := h q hq.ne_zero
    have hpos : 0 < (m : ℤ) := by exact_mod_cast hm
    simp only [scaledMultiplicity, multiplicity_self, Nat.cast_one, mul_one] at hqval
    apply dvd_of_multiplicity_pos
    by_contra hzero
    have : multiplicity p q = 0 := Nat.eq_zero_of_not_pos hzero
    simp [this] at hqval
    omega
  have hassoc : Associated p q := by
    rcases hpq with ⟨r, hr⟩
    have hu : IsUnit r := (hq.irreducible.isUnit_or_isUnit hr).resolve_left hp.not_unit
    exact ⟨hu.unit, by simpa using hr.symm⟩
  have hqval := h q hq.ne_zero
  have hmult : multiplicity p q = 1 := by
    rw [multiplicity_eq_of_associated_right hassoc.symm, multiplicity_self]
  simpa [scaledMultiplicity, hmult] using hqval

/-- The prime in a strictly positive multiplicity model is unique up to associates. -/
theorem scaledMultiplicity_associated {p q : k[X]} {n m : ℕ}
    (hp : Prime p) (hq : Prime q) (hn : 0 < n) (hm : 0 < m)
    (h : ∀ f : k[X], f ≠ 0 → scaledMultiplicity p n f = scaledMultiplicity q m f) :
    Associated p q := by
  have hpq : p ∣ q := by
    apply dvd_of_multiplicity_pos
    have hqval := h q hq.ne_zero
    simp only [scaledMultiplicity, multiplicity_self, Nat.cast_one, mul_one] at hqval
    by_contra hzero
    have : multiplicity p q = 0 := Nat.eq_zero_of_not_pos hzero
    simp [this] at hqval
    have : 0 < (m : ℤ) := by exact_mod_cast hm
    omega
  rcases hpq with ⟨r, hr⟩
  have hu : IsUnit r := (hq.irreducible.isUnit_or_isUnit hr).resolve_left hp.not_unit
  exact ⟨hu.unit, by simpa using hr.symm⟩

end Polynomial
