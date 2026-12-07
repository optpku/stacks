module

public import ReasLib.RingTheory.MvPolynomial.Fin
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-Variable Homogenization

This leaf owns the standard affine chart of a polynomial ring in `Fin (n + 1)`
variables: the first variable is specialized to `1`, while the remaining
variables are reindexed by `Fin.succ`.  It also packages homogenization to a
chosen total degree and the formulas relating these two operations.

The API deliberately does not choose an ideal or a grading on a quotient.
Those applications belong to downstream geometry or commutative-algebra files.
-/

@[expose] public section

open scoped BigOperators

universe u

namespace MvPolynomial.Homogenization

variable {R : Type u}

section

variable [CommSemiring R]

/-- Tag `061R`: specialize the first variable of a finite multivariate
polynomial ring to `1` and reindex all successor variables. -/
@[stacks 061R "finite-variable dehomogenization"]
noncomputable def dehomogenize {n : ℕ} :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.Fin.evalHead (A := R) 1 n

/-- Dehomogenization sends the distinguished first variable to `1`. -/
@[simp, stacks 061R "dehomogenization on first variable"]
theorem dehomogenize_X_zero {n : ℕ} :
    dehomogenize (R := R) (n := n) (MvPolynomial.X 0) = 1 := by
  simpa [dehomogenize] using (MvPolynomial.Fin.evalHead_one_X_zero (A := R) n)

/-- Dehomogenization reindexes every successor variable to its affine
counterpart. -/
@[simp, stacks 061R "dehomogenization on successor variable"]
theorem dehomogenize_X_succ {n : ℕ} (i : Fin n) :
    dehomogenize (R := R) (n := n) (MvPolynomial.X i.succ) = MvPolynomial.X i := by
  simpa [dehomogenize] using (MvPolynomial.Fin.evalHead_X_succ (A := R) 1 n i)

/-- Homogenization to a fixed total degree, bundled as an `R`-linear map. -/
@[stacks 061R "homogenization linear map"]
noncomputable def homogenizeToLM {n : ℕ} (d : ℕ) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin (n + 1)) R :=
  Finset.sum (Finset.range (d + 1)) fun i ↦
    (LinearMap.mulLeft R
      (MvPolynomial.X (0 : Fin (n + 1)) ^ (d - i))).comp
      ((MvPolynomial.rename (R := R) Fin.succ).toLinearMap.comp
        (MvPolynomial.homogeneousComponent (σ := Fin n) (R := R) i))

/-- Tag `061R`: homogenize a finite multivariate polynomial to total degree
`d` by inserting powers of the first variable into its homogeneous pieces.
Components above `d` are omitted, so applications normally assume
`p.totalDegree ≤ d`. -/
@[stacks 061R "finite-variable homogenization to a degree"]
noncomputable def homogenizeTo {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin (n + 1)) R :=
  homogenizeToLM (R := R) d p

/-- Homogenization to any degree sends the zero polynomial to zero. -/
@[simp, stacks 061R "homogenization of zero"]
theorem homogenizeTo_zero {n : ℕ} (d : ℕ) :
    homogenizeTo (R := R) (n := n) d 0 = 0 := by
  simp [homogenizeTo, homogenizeToLM]

/-- Homogenization to a fixed degree is additive. -/
@[simp, stacks 061R "homogenization addition"]
theorem homogenizeTo_add {n : ℕ} (d : ℕ)
    (p q : MvPolynomial (Fin n) R) :
    homogenizeTo (R := R) d (p + q) =
      homogenizeTo (R := R) d p + homogenizeTo (R := R) d q := by
  simp [homogenizeTo, homogenizeToLM, map_add]

/-- Homogenization to a fixed degree commutes with `R`-scalar multiplication. -/
@[simp, stacks 061R "homogenization scalar multiplication"]
theorem homogenizeTo_smul {n : ℕ}
    (c : R) (p : MvPolynomial (Fin n) R) (d : ℕ) :
    homogenizeTo (R := R) d (c • p) = c • homogenizeTo (R := R) d p := by
  simp [homogenizeTo, homogenizeToLM, map_smul]

/-- Applying `homogenizeToLM` is the original homogenization operation. -/
@[simp, stacks 061R "homogenization linear map application"]
theorem homogenizeToLM_apply {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) R) :
    homogenizeToLM (R := R) d p = homogenizeTo (R := R) d p := rfl

/-- Homogenizing a degree-`d` homogeneous polynomial only reindexes its
variables. -/
@[stacks 061R "homogenization of a homogeneous polynomial"]
theorem homogenizeTo_of_isHomogeneous {n d : ℕ}
    {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous d) :
    homogenizeTo (R := R) d p = MvPolynomial.rename Fin.succ p := by
  classical
  simp [homogenizeTo, homogenizeToLM]
  rw [Finset.sum_eq_single d]
  · change MvPolynomial.X (0 : Fin (n + 1)) ^ (d - d) *
      MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent d p) =
      MvPolynomial.rename Fin.succ p
    rw [MvPolynomial.homogeneousComponent_eq_self hp]
    simp
  · intro b hb hbd
    change MvPolynomial.X (0 : Fin (n + 1)) ^ (d - b) *
      MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent b p) = 0
    rw [MvPolynomial.homogeneousComponent_of_mem hp]
    simp [hbd]
  · intro hd
    simp only [Finset.mem_range] at hd
    omega

/-- Homogenization of a coefficient constant is the corresponding power of
the first variable times that constant. -/
@[simp, stacks 061R "homogenization of a constant"]
theorem homogenizeTo_C {n : ℕ} (d : ℕ) (r : R) :
    homogenizeTo (R := R) (n := n) d (MvPolynomial.C r) =
      MvPolynomial.X (0 : Fin (n + 1)) ^ d * MvPolynomial.C r := by
  classical
  simp [homogenizeTo, homogenizeToLM,
    MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C _ r)]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b hb hbd
    simp [hbd]
  · intro h0
    simp only [Finset.mem_range] at h0
    omega

/-- Homogenization to degree `d` is homogeneous of degree `d`. -/
@[stacks 061R "homogenization is homogeneous"]
theorem homogenizeTo_isHomogeneous {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) R) :
    (homogenizeTo (R := R) d p).IsHomogeneous d := by
  classical
  simp [homogenizeTo, homogenizeToLM]
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  have hid : i ≤ d := by
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hpow : ((MvPolynomial.X (0 : Fin (n + 1)) :
      MvPolynomial (Fin (n + 1)) R) ^ (d - i)).IsHomogeneous (d - i) :=
    by simpa using
      (MvPolynomial.isHomogeneous_X (σ := Fin (n + 1)) (R := R) (0 : Fin (n + 1))).pow (d - i)
  have hcomp : (MvPolynomial.rename Fin.succ
      (MvPolynomial.homogeneousComponent i p)).IsHomogeneous i :=
    (MvPolynomial.homogeneousComponent_isHomogeneous i p).rename_isHomogeneous
  convert hpow.mul hcomp using 1 <;> omega

/-- Dehomogenization after the successor-variable rename is the identity. -/
@[simp, stacks 061R "dehomogenization after tail rename"]
theorem dehomogenize_rename_succ {n : ℕ} (p : MvPolynomial (Fin n) R) :
    dehomogenize (R := R) (n := n) (MvPolynomial.rename Fin.succ p) = p := by
  simpa [dehomogenize, MvPolynomial.Fin.includeTail] using
    (MvPolynomial.Fin.evalHead_includeTail (A := R) 1 n p)

/-- Dehomogenizing a homogenization recovers the original polynomial when the
chosen degree bounds its total degree. -/
@[stacks 061R "dehomogenization after homogenization"]
theorem dehomogenize_homogenizeTo {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) R)
    (hp : p.totalDegree ≤ d) :
    dehomogenize (R := R) (n := n) (homogenizeTo (R := R) d p) = p := by
  classical
  simp [homogenizeTo, homogenizeToLM,
    dehomogenize_rename_succ]
  calc
    (∑ i ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent i p) =
        ∑ i ∈ Finset.range (p.totalDegree + 1),
          MvPolynomial.homogeneousComponent i p := by
      symm
      apply Finset.sum_subset
      · exact (Finset.range_subset_range).2 (Nat.succ_le_succ hp)
      · intro i hi hnot
        apply MvPolynomial.homogeneousComponent_eq_zero
        simp only [Finset.mem_range] at hnot
        omega
    _ = p := MvPolynomial.sum_homogeneousComponent p

/-- In the `finSuccEquiv` presentation, reindexing successor variables gives
a constant polynomial in the first variable. -/
@[simp, stacks 061R "finSucc equivalence after tail rename"]
theorem finSuccEquiv_rename_succ {n : ℕ} (p : MvPolynomial (Fin n) R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
      simp [map_mul, hp, MvPolynomial.finSuccEquiv_X_succ]

/-- Dehomogenization is evaluation at `1` in the first-variable polynomial
presentation supplied by `MvPolynomial.finSuccEquiv`. -/
@[stacks 061R "dehomogenization as first-variable evaluation"]
theorem dehomogenize_eq_eval_finSuccEquiv {n : ℕ} (q : MvPolynomial (Fin (n + 1)) R) :
    dehomogenize (R := R) (n := n) q =
      Polynomial.eval (1 : MvPolynomial (Fin n) R) (MvPolynomial.finSuccEquiv R n q) := by
  simpa [dehomogenize] using
    (MvPolynomial.Fin.evalHead_eq_eval_finSuccEquiv (A := R) 1 n q)

/-- A degree-`d` homogeneous polynomial dehomogenizes to the sum of its
`finSuccEquiv` coefficients through degree `d`. -/
@[stacks 061R "dehomogenization coefficient sum"]
theorem dehomogenize_eq_sum_finSuccEquiv_coeff_of_isHomogeneous {n d : ℕ}
    {q : MvPolynomial (Fin (n + 1)) R} (hq : q.IsHomogeneous d) :
    dehomogenize (R := R) (n := n) q =
      Finset.sum (Finset.range (d + 1)) fun j ↦
        (MvPolynomial.finSuccEquiv R n q).coeff j := by
  have hdeg : (MvPolynomial.finSuccEquiv R n q).natDegree < d + 1 := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree q 0).trans hq.totalDegree_le)
  rw [dehomogenize_eq_eval_finSuccEquiv,
    Polynomial.eval_eq_sum_range' hdeg]
  simp [one_pow, mul_one]

namespace FinSuccEquiv

/-- The `i`-th first-variable coefficient of a degree-`d` homogeneous
polynomial is the `(d - i)` homogeneous component of its dehomogenization. -/
@[stacks 061R "homogeneous coefficient after dehomogenization"]
theorem coeff_eq_homogeneousComponent {n d i : ℕ}
    {q : MvPolynomial (Fin (n + 1)) R} (hq : q.IsHomogeneous d) (hi : i ≤ d) :
    (MvPolynomial.finSuccEquiv R n q).coeff i =
      MvPolynomial.homogeneousComponent (d - i) (dehomogenize (R := R) (n := n) q) := by
  classical
  rw [dehomogenize_eq_sum_finSuccEquiv_coeff_of_isHomogeneous hq]
  rw [map_sum]
  rw [Finset.sum_eq_single i]
  · rw [MvPolynomial.homogeneousComponent_of_mem
      (hq.finSuccEquiv_coeff_isHomogeneous i (d - i) (Nat.add_sub_of_le hi))]
    simp
  · intro j hj hji
    have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hcomp := hq.finSuccEquiv_coeff_isHomogeneous j (d - j)
      (Nat.add_sub_of_le hjd)
    rw [MvPolynomial.homogeneousComponent_of_mem hcomp]
    have hne : d - i ≠ d - j := by omega
    simp [hne]
  · intro hni
    exact (hni (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim

/-- The first-variable coefficients of a degree-`d` homogenization are the
homogeneous components of the source polynomial in complementary degrees. -/
@[stacks 061R "homogenization coefficient formula"]
theorem coeff_homogenizeTo {n : ℕ} (d k : ℕ)
    (p : MvPolynomial (Fin n) R) :
    (MvPolynomial.finSuccEquiv R n (homogenizeTo (R := R) d p)).coeff k =
      if k ≤ d then MvPolynomial.homogeneousComponent (d - k) p else 0 := by
  classical
  by_cases hk : k ≤ d
  · rw [if_pos hk]
    rw [coeff_eq_homogeneousComponent (hq := homogenizeTo_isHomogeneous d p) hk]
    have hde : dehomogenize (R := R) (n := n)
          (homogenizeTo (R := R) d p) =
        ∑ i ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent i p := by
      simp [homogenizeTo, homogenizeToLM, dehomogenize_rename_succ]
    rw [hde, map_sum]
    rw [Finset.sum_eq_single (d - k)]
    · rw [MvPolynomial.homogeneousComponent_eq_self
        (MvPolynomial.homogeneousComponent_isHomogeneous (d - k) p)]
    · intro i hi hne
      rw [MvPolynomial.homogeneousComponent_of_mem
        (MvPolynomial.homogeneousComponent_isHomogeneous i p)]
      have hne' : d - k ≠ i := by omega
      simp [hne']
    · intro hnot
      simp only [Finset.mem_range] at hnot
      omega
  · rw [if_neg hk]
    have hdeg :
        (MvPolynomial.finSuccEquiv R n (homogenizeTo (R := R) d p)).natDegree ≤ d := by
      rw [MvPolynomial.natDegree_finSuccEquiv]
      exact (MvPolynomial.degreeOf_le_totalDegree _ 0).trans
        (homogenizeTo_isHomogeneous d p).totalDegree_le
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_lt hdeg (Nat.lt_of_not_ge hk)

end FinSuccEquiv

/-- Raising a permitted homogenization degree multiplies the minimal
homogenization by the corresponding first-variable power. -/
@[stacks 061R "homogenization degree shift"]
theorem homogenizeTo_eq_X_zero_pow_mul_totalDegree {n : ℕ} (d : ℕ)
    (p : MvPolynomial (Fin n) R) (hp : p.totalDegree ≤ d) :
    homogenizeTo (R := R) d p =
      MvPolynomial.X (0 : Fin (n + 1)) ^ (d - p.totalDegree) *
        homogenizeTo (R := R) p.totalDegree p := by
  classical
  apply (MvPolynomial.finSuccEquiv R n).injective
  apply Polynomial.ext
  intro k
  simp [map_mul, MvPolynomial.finSuccEquiv_X_zero,
    Polynomial.coeff_X_pow_mul']
  rw [MvPolynomial.Homogenization.FinSuccEquiv.coeff_homogenizeTo]
  by_cases hk : k ≤ d
  · simp only [if_pos hk]
    by_cases hshift : d ≤ k + p.totalDegree
    · simp only [if_pos hshift]
      have hk' : k - (d - p.totalDegree) ≤ p.totalDegree := by omega
      rw [MvPolynomial.Homogenization.FinSuccEquiv.coeff_homogenizeTo]
      rw [if_pos hk']
      have : p.totalDegree - (k - (d - p.totalDegree)) = d - k := by omega
      rw [this]
    · simp only [if_neg hshift]
      have hzero : p.totalDegree < d - k := by omega
      exact MvPolynomial.homogeneousComponent_eq_zero (φ := p) (n := d - k) hzero
  · simp only [if_neg hk]
    by_cases hshift : d ≤ k + p.totalDegree
    · simp only [if_pos hshift]
      rw [MvPolynomial.Homogenization.FinSuccEquiv.coeff_homogenizeTo]
      have hk' : k - (d - p.totalDegree) > p.totalDegree := by omega
      simp only [if_neg (Nat.not_le_of_gt hk')]
    · simp only [if_neg hshift]

/-- Dehomogenizing a degree-`d` homogeneous polynomial cannot increase total
degree beyond `d`. -/
@[stacks 061R "dehomogenization total degree bound"]
theorem dehomogenize_totalDegree_le_of_isHomogeneous {n d : ℕ}
    {q : MvPolynomial (Fin (n + 1)) R} (hq : q.IsHomogeneous d) :
    (dehomogenize (R := R) (n := n) q).totalDegree ≤ d := by
  classical
  rw [dehomogenize_eq_sum_finSuccEquiv_coeff_of_isHomogeneous hq]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  have hid : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact (hq.finSuccEquiv_coeff_isHomogeneous i (d - i) (Nat.add_sub_of_le hid)).totalDegree_le.trans
    (Nat.sub_le d i)

/-- Homogenizing the dehomogenization of a degree-`d` homogeneous polynomial
recovers that polynomial. -/
@[stacks 061R "homogeneous reconstruction after dehomogenization"]
theorem homogenizeTo_dehomogenize_of_isHomogeneous {n d : ℕ}
    {q : MvPolynomial (Fin (n + 1)) R} (hq : q.IsHomogeneous d) :
    homogenizeTo (R := R) d (dehomogenize (R := R) (n := n) q) = q := by
  classical
  apply (MvPolynomial.finSuccEquiv R n).injective
  apply Polynomial.ext
  intro k
  rw [MvPolynomial.Homogenization.FinSuccEquiv.coeff_homogenizeTo]
  by_cases hk : k ≤ d
  · simp only [if_pos hk]
    exact (MvPolynomial.Homogenization.FinSuccEquiv.coeff_eq_homogeneousComponent hq hk).symm
  · simp only [if_neg hk]
    have hdeg : (MvPolynomial.finSuccEquiv R n q).natDegree ≤ d := by
      rw [MvPolynomial.natDegree_finSuccEquiv]
      exact (MvPolynomial.degreeOf_le_totalDegree q 0).trans hq.totalDegree_le
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt hdeg (Nat.lt_of_not_ge hk))).symm

/-- Dehomogenization is surjective, with the successor-variable rename as a
canonical representative. -/
@[stacks 061R "dehomogenization surjective"]
theorem dehomogenize_surjective {n : ℕ} :
    Function.Surjective (dehomogenize (R := R) (n := n)) := by
  intro p
  exact ⟨MvPolynomial.rename Fin.succ p, dehomogenize_rename_succ p⟩

/-- Homogenization to a fixed degree commutes with finite sums. -/
@[stacks 061R "homogenization finite sum"]
theorem homogenizeTo_sum {n : ℕ} {α : Type*}
    (d : ℕ) (s : Finset α) (f : α → MvPolynomial (Fin n) R) :
    homogenizeTo (R := R) d (∑ a ∈ s, f a) =
      ∑ a ∈ s, homogenizeTo (R := R) d (f a) := by
  simp [homogenizeTo, homogenizeToLM]

/-- Homogenization commutes with the standard finite support expansion of a
multivariate polynomial. -/
@[stacks 061R "homogenization support expansion"]
theorem homogenizeTo_supportExpansion {n d : ℕ} (p : MvPolynomial (Fin n) R) :
    homogenizeTo (R := R) d p =
      ∑ m ∈ p.support,
        homogenizeTo (R := R) d (MvPolynomial.monomial m (p.coeff m)) := by
  calc
    homogenizeTo (R := R) d p =
        homogenizeTo (R := R) d
          (∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m)) := by
      exact congrArg (homogenizeTo (R := R) d) (MvPolynomial.as_sum p)
    _ = ∑ m ∈ p.support,
        homogenizeTo (R := R) d (MvPolynomial.monomial m (p.coeff m)) := by
      exact homogenizeTo_sum d p.support
        (fun m ↦ MvPolynomial.monomial m (p.coeff m))

/-- If `p` is homogeneous of degree `i`, its degree-`d` homogenization is the
successor rename multiplied by the remaining first-variable power. -/
@[stacks 061R "homogeneous polynomial degree shift"]
theorem homogenizeTo_eq_X_zero_pow_mul_of_isHomogeneous {n i d : ℕ}
    {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous i) (hid : i ≤ d) :
    homogenizeTo (R := R) d p =
      MvPolynomial.X (0 : Fin (n + 1)) ^ (d - i) * MvPolynomial.rename Fin.succ p := by
  by_cases hp0 : p = 0
  · subst p
    simp [homogenizeTo_zero]
  · have hti : p.totalDegree = i := hp.totalDegree hp0
    rw [homogenizeTo_eq_X_zero_pow_mul_totalDegree d p
      (hp.totalDegree_le.trans hid)]
    simp [hti, homogenizeTo_of_isHomogeneous hp]

end

section

variable [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.decomposition
attribute [local instance] MvPolynomial.HomogeneousSubmodule.gradedMonoid

/-- Tag `061R`: the homogeneous ideal generated by the minimal-degree
homogenizations of elements of an affine ideal. -/
@[stacks 061R "homogenized ideal"]
noncomputable def homogenizedIdeal {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R)) :
    Ideal (MvPolynomial (Fin (n + 1)) R) :=
  Ideal.span (Set.range fun p : I ↦
    homogenizeTo (R := R) p.1.totalDegree p.1)

namespace HomogenizedIdeal

/-- Homogenize every element of an affine ideal in a degree at least `m` and take the ideal
generated by those homogeneous representatives.  The lower bound is part of the construction, so
`atLeast I 1` is the standard positive-degree variant used for affine cone charts. -/
@[stacks 061R "homogenized ideal with a degree lower bound"]
noncomputable def atLeast {n : ℕ} (I : Ideal (MvPolynomial (Fin n) R)) (m : ℕ) :
    Ideal (MvPolynomial (Fin (n + 1)) R) :=
  Ideal.span (Set.range fun p : I ↦
    homogenizeTo (R := R) (max p.1.totalDegree m) p.1)

/-- The lower-bounded homogenized ideal is homogeneous for the standard polynomial grading. -/
@[stacks 061R "lower-bounded homogenized ideal is homogeneous"]
theorem atLeast_isHomogeneous {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R)) (m : ℕ) :
    (atLeast (R := R) I m).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) := by
  apply Ideal.homogeneous_span
  intro x hx
  rcases hx with ⟨p, rfl⟩
  exact ⟨max p.1.totalDegree m,
    homogenizeTo_isHomogeneous (R := R) (max p.1.totalDegree m) p.1⟩

/-- Dehomogenization sends a lower-bounded homogenized ideal into its affine source ideal. -/
@[stacks 061R "lower-bounded homogenized ideal dehomogenization"]
theorem atLeast_le_comap_dehomogenize {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R)) (m : ℕ) :
    atLeast (R := R) I m ≤
      Ideal.comap (dehomogenize (R := R) (n := n)) I := by
  rw [atLeast]
  apply (Ideal.span_le).2
  rintro _ ⟨p, rfl⟩
  change dehomogenize (R := R) (n := n)
      (homogenizeTo (R := R) (max p.1.totalDegree m) p.1) ∈ I
  rw [dehomogenize_homogenizeTo (R := R) (max p.1.totalDegree m) p.1
    (Nat.le_max_left _ _)]
  exact p.2

/-- Every element of a positive lower-bounded homogenized ideal has zero constant coefficient.
The positivity hypothesis is explicit because `atLeast I 0` can contain constants. -/
@[stacks 061R "positive homogenized ideal constant coefficient"]
theorem constantCoeff_eq_zero_of_mem_atLeast {n m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R)) (hm : 0 < m)
    {q : MvPolynomial (Fin (n + 1)) R}
    (hq : q ∈ atLeast (R := R) I m) :
    MvPolynomial.constantCoeff q = 0 := by
  have hle : atLeast (R := R) I m ≤
      Ideal.comap (MvPolynomial.constantCoeff :
        MvPolynomial (Fin (n + 1)) R →+* R) ⊥ := by
    rw [atLeast]
    apply (Ideal.span_le).2
    rintro _ ⟨p, rfl⟩
    change MvPolynomial.constantCoeff
      (homogenizeTo (R := R) (max p.1.totalDegree m) p.1) = 0
    rw [MvPolynomial.constantCoeff_eq]
    apply MvPolynomial.IsHomogeneous.coeff_eq_zero
      (homogenizeTo_isHomogeneous (R := R) (max p.1.totalDegree m) p.1)
    simp only [map_zero]
    exact (ne_of_gt (lt_of_lt_of_le hm (Nat.le_max_right _ _))).symm
  have hq' := hle hq
  exact hq'

/-- A constant belongs to a positive lower-bounded homogenized ideal exactly when its scalar is
zero.  This is the degree-zero separation API used by quotient charts. -/
@[stacks 061R "positive homogenized ideal constant membership"]
theorem mem_atLeast_C_iff {n m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R)) (hm : 0 < m) (r : R) :
    MvPolynomial.C r ∈ atLeast (R := R) I m ↔ r = 0 := by
  constructor
  · intro h
    have hc := constantCoeff_eq_zero_of_mem_atLeast (R := R) I hm h
    simpa [MvPolynomial.constantCoeff_C] using hc
  · intro hr
    subst r
    simpa using (atLeast (R := R) I m).zero_mem

/-- A homogenization of an element of the affine ideal lies in its
homogenized ideal at every sufficiently large degree. -/
@[stacks 061R "homogenized ideal contains degree shifts"]
theorem homogenizeTo_mem {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) R)} (p : I) {d : ℕ} (hp : p.1.totalDegree ≤ d) :
    homogenizeTo (R := R) d p.1 ∈ homogenizedIdeal (R := R) I := by
  have hgen : homogenizeTo (R := R) p.1.totalDegree p.1 ∈
      homogenizedIdeal (R := R) I := by
    apply Ideal.subset_span
    exact ⟨p, rfl⟩
  rw [homogenizeTo_eq_X_zero_pow_mul_totalDegree d p.1 hp]
  exact (homogenizedIdeal (R := R) I).mul_mem_left _ hgen

/-- A homogeneous polynomial belongs to the homogenized ideal when its
dehomogenization belongs to the affine ideal. -/
@[stacks 061R "homogenized ideal homogeneous membership"]
theorem mem_of_isHomogeneous_of_dehomogenize_mem {n d : ℕ}
    {I : Ideal (MvPolynomial (Fin n) R)} {q : MvPolynomial (Fin (n + 1)) R}
    (hq : q.IsHomogeneous d) (hdehom : dehomogenize (R := R) (n := n) q ∈ I) :
    q ∈ homogenizedIdeal (R := R) I := by
  let p : I := ⟨dehomogenize (R := R) (n := n) q, hdehom⟩
  have hpdeg : p.1.totalDegree ≤ d :=
    dehomogenize_totalDegree_le_of_isHomogeneous (R := R) hq
  have hm := homogenizeTo_mem (R := R) p hpdeg
  rw [homogenizeTo_dehomogenize_of_isHomogeneous (R := R) hq] at hm
  exact hm

/-- The homogenized ideal is homogeneous for the standard polynomial
grading. -/
@[stacks 061R "homogenized ideal is homogeneous"]
theorem isHomogeneous {n : ℕ} (I : Ideal (MvPolynomial (Fin n) R)) :
    (homogenizedIdeal (R := R) I).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) := by
  rw [homogenizedIdeal]
  apply Ideal.homogeneous_span
  intro x hx
  rcases hx with ⟨p, rfl⟩
  exact ⟨p.1.totalDegree, homogenizeTo_isHomogeneous (R := R) p.1.totalDegree p.1⟩

/-- Dehomogenization maps the homogenized ideal into its affine source
ideal. -/
@[stacks 061R "homogenized ideal dehomogenization compatibility"]
theorem le_comap_dehomogenize {n : ℕ} (I : Ideal (MvPolynomial (Fin n) R)) :
    homogenizedIdeal (R := R) I ≤
      Ideal.comap (dehomogenize (R := R) (n := n)) I := by
  rw [homogenizedIdeal]
  apply (Ideal.span_le).2
  rintro _ ⟨p, rfl⟩
  change dehomogenize (R := R) (n := n)
      (homogenizeTo (R := R) p.1.totalDegree p.1) ∈ I
  rw [dehomogenize_homogenizeTo (R := R) p.1.totalDegree p.1 le_rfl]
  exact p.2

end HomogenizedIdeal

/-- The descended dehomogenization sends the first-variable quotient class to
`1`. -/
@[simp, stacks 061R "quotient dehomogenization on first variable"]
theorem dehomogenizeQuotient_mk_X_zero {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R))
    (J : Ideal (MvPolynomial (Fin (n + 1)) R))
    (hJ : J ≤ Ideal.comap (dehomogenize (R := R) (n := n)) I) :
    Ideal.quotientMapₐ I (dehomogenize (R := R) (n := n)) hJ
        (Ideal.Quotient.mk J (MvPolynomial.X (0 : Fin (n + 1)))) = 1 := by
  rw [Ideal.quotient_map_mkₐ]
  simp [dehomogenize_X_zero]

/-- The quotient class of the first variable maps to a unit under descended
dehomogenization. -/
@[stacks 061R "quotient dehomogenization first variable is a unit"]
theorem dehomogenizeQuotient_mk_X_zero_isUnit {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R))
    (J : Ideal (MvPolynomial (Fin (n + 1)) R))
    (hJ : J ≤ Ideal.comap (dehomogenize (R := R) (n := n)) I) :
    IsUnit
      (Ideal.quotientMapₐ I (dehomogenize (R := R) (n := n)) hJ
        (Ideal.Quotient.mk J (MvPolynomial.X (0 : Fin (n + 1))))) := by
  rw [dehomogenizeQuotient_mk_X_zero]
  exact isUnit_one

/-- The descended dehomogenization sends a successor-variable representative
to its affine quotient class. -/
@[simp, stacks 061R "quotient dehomogenization after tail rename"]
theorem dehomogenizeQuotient_mk_rename_succ {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R))
    (J : Ideal (MvPolynomial (Fin (n + 1)) R))
    (hJ : J ≤ Ideal.comap (dehomogenize (R := R) (n := n)) I)
    (p : MvPolynomial (Fin n) R) :
    Ideal.quotientMapₐ I (dehomogenize (R := R) (n := n)) hJ
        (Ideal.Quotient.mk J (MvPolynomial.rename Fin.succ p)) =
      Ideal.Quotient.mk I p := by
  rw [Ideal.quotient_map_mkₐ, dehomogenize_rename_succ]
  rfl

/-- The descended dehomogenization sends any bounded homogenization to its
affine quotient class. -/
@[simp, stacks 061R "quotient dehomogenization after homogenization"]
theorem dehomogenizeQuotient_mk_homogenizeTo {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R))
    (J : Ideal (MvPolynomial (Fin (n + 1)) R))
    (hJ : J ≤ Ideal.comap (dehomogenize (R := R) (n := n)) I)
    (d : ℕ) (p : MvPolynomial (Fin n) R) (hp : p.totalDegree ≤ d) :
    Ideal.quotientMapₐ I (dehomogenize (R := R) (n := n)) hJ
        (Ideal.Quotient.mk J (homogenizeTo (R := R) d p)) =
      Ideal.Quotient.mk I p := by
  rw [Ideal.quotient_map_mkₐ,
    dehomogenize_homogenizeTo (R := R) d p hp]
  rfl

/-- Tag `061R`: after quotient dehomogenization, the ordinary localization
away from the first variable maps canonically to the affine quotient as an
`R`-algebra homomorphism. -/
@[stacks 061R "quotient dehomogenization away map"]
noncomputable def dehomogenizeQuotientAway {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R))
    (J : Ideal (MvPolynomial (Fin (n + 1)) R))
    (hJ : J ≤ Ideal.comap (dehomogenize (R := R) (n := n)) I) :
    Localization.Away (Ideal.Quotient.mk J (MvPolynomial.X (0 : Fin (n + 1)))) →ₐ[R]
      (MvPolynomial (Fin n) R ⧸ I) :=
  IsLocalization.Away.liftAlgHom
    (S := Localization.Away (Ideal.Quotient.mk J (MvPolynomial.X (0 : Fin (n + 1)))))
    (P := MvPolynomial (Fin n) R ⧸ I) (A := R)
    (f := Ideal.quotientMapₐ I (dehomogenize (R := R) (n := n)) hJ)
    (Ideal.Quotient.mk J (MvPolynomial.X (0 : Fin (n + 1))))
    (by
      rw [Ideal.quotient_map_mkₐ]
      simp only [dehomogenize,
        MvPolynomial.Fin.evalHead, MvPolynomial.aeval_X, Fin.cases_zero,
        map_one]
      exact isUnit_one)

/-- The quotient dehomogenization map on the first-variable chart sends
`a / X₀^j` to the dehomogenized quotient class of `a`. -/
@[simp, stacks 061R "quotient dehomogenization away representative"]
theorem dehomogenizeQuotientAway_mk {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R))
    (J : Ideal (MvPolynomial (Fin (n + 1)) R))
    (hJ : J ≤ Ideal.comap (dehomogenize (R := R) (n := n)) I)
    (a : MvPolynomial (Fin (n + 1)) R ⧸ J) (j : ℕ) :
    dehomogenizeQuotientAway (R := R) (n := n) I J hJ
      (Localization.mk a
        ⟨(Ideal.Quotient.mk J (MvPolynomial.X (0 : Fin (n + 1)))) ^ j, ⟨j, rfl⟩⟩) =
      Ideal.quotientMapₐ I (dehomogenize (R := R) (n := n)) hJ a := by
  simp [dehomogenizeQuotientAway, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift, Localization.mk_eq_mk', IsLocalization.lift_mk',
    IsUnit.liftRight, Units.mul_inv_eq_iff_eq_mul, Ideal.quotient_map_mkₐ,
    dehomogenize_X_zero]

end

end MvPolynomial.Homogenization
