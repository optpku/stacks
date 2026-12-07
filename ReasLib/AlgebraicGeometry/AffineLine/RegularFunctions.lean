module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import ReasLib.AlgebraicGeometry.AffineSpace.RegularFunctions

/-!
# Classical regular functions on the affine line

The real and p-adic examples use the affine-space regular-function API with index type
`Fin 1`. A scalar `x` corresponds to the constant point `fun _ : Fin 1 ↦ x`;
a point is read as a scalar by evaluating at `0`. There is no separate affine-line
notion of regular or polynomial function.
-/

@[expose] public section

noncomputable section

universe u

namespace Polynomial

variable {k : Type u} [Field k]

private theorem eval_unique_fin1 (q : MvPolynomial (Fin 1) k) (x : Fin 1 → k) :
    ((MvPolynomial.uniqueAlgEquiv k (Fin 1)) q).eval (x 0) =
      MvPolynomial.eval x q := by
  change Polynomial.eval₂ (RingHom.id k) (x 0) _ =
    MvPolynomial.eval₂ (RingHom.id k) x q
  simpa using (MvPolynomial.eval₂_uniqueAlgEquiv (f := q) (φ := RingHom.id k) (a := x))

private theorem eval_unique_fin1_symm (p : Polynomial k) (x : Fin 1 → k) :
    MvPolynomial.eval x ((MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm p) =
      p.eval (x 0) := by
  change MvPolynomial.eval₂ (RingHom.id k) x _ =
    Polynomial.eval₂ (RingHom.id k) (x 0) p
  simpa using (MvPolynomial.eval₂_uniqueAlgEquiv_symm (f := p) (φ := RingHom.id k) (a := x))

/-- The function `x ↦ (1 + x ^ 2)⁻¹` on the real line. -/
def invOneAddSq : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹

private theorem isRegular_inv_eval (q : Polynomial k) (hq : ∀ x, q.eval x ≠ 0) :
    MvPolynomial.IsRegularFunction
      (fun z : (Set.univ : Set (Fin 1 → k)) => (q.eval (z.val 0))⁻¹) := by
  intro z
  refine ⟨Set.univ, ?_, z.property, 1,
    (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm q, ?_, ?_⟩
  · exact ⟨Set.Subset.rfl, ⊤, by simp⟩
  · intro point _
    rw [eval_unique_fin1_symm]
    exact hq (point 0)
  · intro point _
    rw [eval_unique_fin1_symm]
    simp

private theorem not_isPolynomial_inv_eval [Infinite k] (q : Polynomial k)
    (hq : ∀ x, q.eval x ≠ 0) (hdeg : q.natDegree ≠ 0) :
    ¬ MvPolynomial.IsPolynomialFunction
      (fun z : (Set.univ : Set (Fin 1 → k)) => (q.eval (z.val 0))⁻¹) := by
  rintro ⟨r, hr⟩
  let univariate := (MvPolynomial.uniqueAlgEquiv k (Fin 1)) r
  have hmul : q * univariate = 1 := by
    apply Polynomial.funext
    intro x
    have hrx : univariate.eval x = (q.eval x)⁻¹ := by
      rw [show univariate.eval x = MvPolynomial.eval (fun _ : Fin 1 ↦ x) r from
        eval_unique_fin1 r (fun _ : Fin 1 ↦ x)]
      exact (hr ⟨fun _ : Fin 1 ↦ x, Set.mem_univ _⟩).symm
    rw [eval_mul, hrx, eval_one]
    exact mul_inv_cancel₀ (hq x)
  have hd := natDegree_mul (left_ne_zero_of_mul_eq_one hmul)
    (right_ne_zero_of_mul_eq_one hmul)
  rw [hmul, natDegree_one] at hd
  exact hdeg (Nat.add_eq_zero_iff.mp hd.symm).1

/-- The reciprocal of `1 + x ^ 2` is regular on the real affine line but not polynomial. -/
theorem isRegular_not_isPolynomial_invOneAddSq :
    MvPolynomial.IsRegularFunction
        (fun z : (Set.univ : Set (Fin 1 → ℝ)) ↦ invOneAddSq (z.val 0)) ∧
      ¬ MvPolynomial.IsPolynomialFunction
        (fun z : (Set.univ : Set (Fin 1 → ℝ)) ↦ invOneAddSq (z.val 0)) :=
  by
    have hq : ∀ x : ℝ, (X ^ 2 + C 1 : Polynomial ℝ).eval x ≠ 0 := by
      intro x
      simp only [eval_add, eval_pow, eval_X, eval_C]
      exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) zero_lt_one)
    have hdeg : (X ^ 2 + C 1 : Polynomial ℝ).natDegree ≠ 0 := by
      rw [natDegree_X_pow_add_C]
      decide
    simpa [invOneAddSq, add_comm] using
      And.intro (isRegular_inv_eval (X ^ 2 + C 1) hq)
        (not_isPolynomial_inv_eval (X ^ 2 + C 1) hq hdeg)

/-- The function `x ↦ (x ^ 2 - p)⁻¹` on the `p`-adic numbers. -/
def invXSqSubNat (p : ℕ) [Fact p.Prime] : ℚ_[p] → ℚ_[p] :=
  fun x ↦ (x ^ 2 - (p : ℚ_[p]))⁻¹

/-- The reciprocal of `x ^ 2 - p` is regular on the p-adic affine line but not polynomial. -/
theorem isRegular_not_isPolynomial_invXSqSubNat (p : ℕ) [Fact p.Prime] :
    MvPolynomial.IsRegularFunction
        (fun z : (Set.univ : Set (Fin 1 → ℚ_[p])) ↦ invXSqSubNat p (z.val 0)) ∧
      ¬ MvPolynomial.IsPolynomialFunction
        (fun z : (Set.univ : Set (Fin 1 → ℚ_[p])) ↦ invXSqSubNat p (z.val 0)) :=
  by
    have hq : ∀ x : ℚ_[p], (X ^ 2 - C (p : ℚ_[p]) : Polynomial ℚ_[p]).eval x ≠ 0 := by
      intro x hx
      simp only [eval_sub, eval_pow, eval_X, eval_C] at hx
      have hsq : x ^ 2 = (p : ℚ_[p]) := sub_eq_zero.mp hx
      have hv : (2 : ℤ) * x.valuation = 1 := by
        have hv := congrArg Padic.valuation hsq
        simpa only [Padic.valuation_pow, Padic.valuation_p, Nat.cast_ofNat] using hv
      omega
    have hdeg : (X ^ 2 - C (p : ℚ_[p]) : Polynomial ℚ_[p]).natDegree ≠ 0 := by
      rw [natDegree_X_pow_sub_C]
      decide
    simpa [invXSqSubNat] using
      And.intro (isRegular_inv_eval (X ^ 2 - C (p : ℚ_[p])) hq)
        (not_isPolynomial_inv_eval (X ^ 2 - C (p : ℚ_[p])) hq hdeg)

end Polynomial
