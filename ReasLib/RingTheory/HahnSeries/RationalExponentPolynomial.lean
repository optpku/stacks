module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.PNat.Basic
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.RingTheory.Valuation.RationalExponentSeries
public import ReasLib.RingTheory.AdicCompletion.Cofinal

/-!
# Finite-support nonnegative rational-exponent polynomials

The union `⋃ n, κ[t^{1/n}]`, realized as the finite-support subring of
`HahnSeries ℚ≥0 κ`, and its canonical maps to rational-exponent series
and adic completions.
-/

@[expose] public section

noncomputable section

universe u

open HahnSeries

/-- The ring of nonnegative rational-exponent polynomials with coefficients in
`κ`, i.e. Hahn series whose support is finite. -/
def RationalExponentPolynomial (κ : Type u) [CommRing κ] :
    Subring (HahnSeries ℚ≥0 κ) where
  carrier := {f | f.support.Finite}
  add_mem' := by
    intro left right leftFinite rightFinite
    exact (leftFinite.union rightFinite).subset (HahnSeries.support_add_subset left right)
  zero_mem' := by
    simp
  mul_mem' := by
    intro left right leftFinite rightFinite
    exact (leftFinite.image2 (· + ·) rightFinite).subset HahnSeries.support_mul_subset
  one_mem' := by
    exact (Set.finite_singleton (0 : ℚ≥0)).subset HahnSeries.support_single_subset
  neg_mem' := by
    intro series seriesFinite
    exact seriesFinite.subset (HahnSeries.support_neg_subset series)

namespace RationalExponentPolynomial

/-- Membership in `RationalExponentPolynomial κ` is finiteness of support. -/
theorem mem_iff {κ : Type u} [CommRing κ] {f : HahnSeries ℚ≥0 κ} :
    f ∈ RationalExponentPolynomial κ ↔ f.support.Finite :=
  Iff.rfl

/-- The monomial `t` lies in the rational-exponent polynomial ring. -/
theorem t_mem (κ : Type u) [CommRing κ] :
    HahnSeries.single (1 : ℚ≥0) 1 ∈ RationalExponentPolynomial κ := by
  exact (Set.finite_singleton (1 : ℚ≥0)).subset HahnSeries.support_single_subset

/-- The monomial `t` of exponent `1`. -/
def t (κ : Type u) [CommRing κ] : RationalExponentPolynomial κ :=
  ⟨HahnSeries.single (1 : ℚ≥0) 1, t_mem κ⟩

/-- Polynomials in `κ` evaluate at `t^{1/n}` into the finite-support subring. -/
theorem ofPolynomial_mem (κ : Type u) [CommRing κ] (n : ℕ+) (p : Polynomial κ) :
    Polynomial.aeval (HahnSeries.single ((n : ℕ) : ℚ≥0)⁻¹ (1 : κ)) p ∈
      RationalExponentPolynomial κ := by
  have hsingle : HahnSeries.single ((n : ℕ) : ℚ≥0)⁻¹ (1 : κ) ∈
      RationalExponentPolynomial κ :=
    (Set.finite_singleton _).subset HahnSeries.support_single_subset
  induction p using Polynomial.induction_on with
  | C a =>
    simpa only [Polynomial.aeval_C, ← HahnSeries.C_eq_algebraMap] using
      (show HahnSeries.C a ∈ RationalExponentPolynomial κ from
      (Set.finite_singleton _).subset HahnSeries.support_single_subset)
  | add p r hp hr =>
    simpa only [map_add] using (RationalExponentPolynomial κ).add_mem hp hr
  | monomial m a h =>
    simpa only [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X] using
      (RationalExponentPolynomial κ).mul_mem h hsingle

/-- The canonical map `κ[X] →+* RationalExponentPolynomial κ` sending `X` to
the monomial `t^{1/n}`. -/
def ofPolynomial (κ : Type u) [CommRing κ] (n : ℕ+) :
    Polynomial κ →+* RationalExponentPolynomial κ :=
  (Polynomial.aeval (HahnSeries.single ((n : ℕ) : ℚ≥0)⁻¹ (1 : κ))).toRingHom.codRestrict
    (RationalExponentPolynomial κ) (ofPolynomial_mem κ n)

/-- `ofPolynomial κ n` sends `X` to the monomial of exponent `1/n`. -/
theorem ofPolynomial_apply_X (κ : Type u) [CommRing κ] (n : ℕ+) :
    (ofPolynomial κ n Polynomial.X : HahnSeries ℚ≥0 κ) =
      HahnSeries.single ((n : ℕ) : ℚ≥0)⁻¹ 1 :=
  by simp [ofPolynomial]

/-- Constants of `κ` embed as finite-support Hahn series. -/
theorem ofConstant_mem (κ : Type u) [CommRing κ] (a : κ) :
    HahnSeries.C a ∈ RationalExponentPolynomial κ :=
  by exact (Set.finite_singleton (0 : ℚ≥0)).subset HahnSeries.support_single_subset

/-- The canonical map sending a coefficient to the corresponding constant polynomial. -/
def ofConstant (κ : Type u) [CommRing κ] :
    κ →+* RationalExponentPolynomial κ :=
  HahnSeries.C.codRestrict (RationalExponentPolynomial κ) (ofConstant_mem κ)

/-- As a subset of Hahn series, the polynomial ring is the union of the images
of `ofPolynomial κ n`. -/
theorem iUnion_range_ofPolynomial (κ : Type u) [CommRing κ] :
    (RationalExponentPolynomial κ : Set (HahnSeries ℚ≥0 κ)) =
      ⋃ n : ℕ+,
        Set.range
          ((Subring.subtype (RationalExponentPolynomial κ)).comp (ofPolynomial κ n)) :=
  sorry

/-- Finite support implies the initial-interval support condition of
`RationalExponentSeries`. -/
theorem le_rationalExponentSeries (κ : Type u) [CommRing κ] :
    RationalExponentPolynomial κ ≤ RationalExponentSeries κ := by
  intro f hf n
  exact (mem_iff.mp hf).subset Set.inter_subset_left

/-- The inclusion of finite-support polynomials into rational-exponent series. -/
def toSeries (κ : Type u) [CommRing κ] :
    RationalExponentPolynomial κ →+* RationalExponentSeries κ :=
  Subring.inclusion (le_rationalExponentSeries κ)

/-- `toSeries` is the subring inclusion into Hahn series. -/
theorem toSeries_apply (κ : Type u) [CommRing κ]
    (f : RationalExponentPolynomial κ) :
    (toSeries κ f : HahnSeries ℚ≥0 κ) = f :=
  rfl

/-- The constant-term map on the rational-exponent polynomial ring. -/
def constantCoeff (κ : Type u) [CommRing κ] :
    RationalExponentPolynomial κ →+* κ where
  toFun f := (f : HahnSeries ℚ≥0 κ).coeff 0
  map_one' := by
    exact HahnSeries.coeff_single_same 0 1
  map_mul' := by
    intro left right
    change ((left : HahnSeries ℚ≥0 κ) * (right : HahnSeries ℚ≥0 κ)).coeff 0 =
      (left : HahnSeries ℚ≥0 κ).coeff 0 * (right : HahnSeries ℚ≥0 κ).coeff 0
    classical
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_single (0, 0)
    · intro exponents membership different
      have sum_zero := (Finset.mem_antidiagonal.mp membership).2.2
      obtain ⟨first_zero, second_zero⟩ := add_eq_zero.mp sum_zero
      exact False.elim (different (Prod.ext first_zero second_zero))
    · intro absent
      by_cases left_zero : (left : HahnSeries ℚ≥0 κ).coeff 0 = 0
      · simp [left_zero]
      by_cases right_zero : (right : HahnSeries ℚ≥0 κ).coeff 0 = 0
      · simp [right_zero]
      exact False.elim (absent (Finset.mem_antidiagonal.mpr
        ⟨left_zero, right_zero, zero_add 0⟩))
  map_zero' := by
    rfl
  map_add' := by
    intro left right
    rfl

/-- The constant-term map is a retraction of `ofConstant`. -/
theorem constantCoeff_comp_ofConstant (κ : Type u) [CommRing κ] :
    (constantCoeff κ).comp (ofConstant κ) = RingHom.id κ :=
  by
    ext a
    simp [constantCoeff, ofConstant]

/-- A multiple of `t^n` has no coefficient below exponent `n`. -/
private theorem coeff_eq_zero_of_mem_span_t_pow (κ : Type u) [CommRing κ]
    (p : RationalExponentPolynomial κ) (n : ℕ) (q : ℚ≥0) (hq : q < n)
    (hp : p ∈ (Ideal.span {t κ}) ^ n) :
    (p : HahnSeries ℚ≥0 κ).coeff q = 0 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hp
  obtain ⟨s, hs⟩ := hp
  have hs' : (p : HahnSeries ℚ≥0 κ) =
      HahnSeries.single (n : ℚ≥0) 1 * (s : HahnSeries ℚ≥0 κ) := by
    have hval := congrArg (fun f : RationalExponentPolynomial κ =>
      (f : HahnSeries ℚ≥0 κ)) hs
    simpa [t, HahnSeries.single_pow] using hval
  rw [hs']
  by_contra hcoeff
  have hmem : q ∈ (HahnSeries.single (n : ℚ≥0) (1 : κ) *
      (s : HahnSeries ℚ≥0 κ)).support := hcoeff
  obtain ⟨a, ha, b, _, hab⟩ := HahnSeries.support_mul_subset hmem
  have ha' : a = (n : ℚ≥0) := Set.mem_singleton_iff.mp
    (HahnSeries.support_single_subset ha)
  subst a
  exact (not_le_of_gt hq) (hab ▸ le_add_of_nonneg_right (zero_le : (0 : ℚ≥0) ≤ b))

/-- The polynomial ring is Hausdorff for the `t`-adic filtration. -/
instance instIsHausdorff_span_t (κ : Type u) [Field κ] :
    IsHausdorff (Ideal.span {t κ}) (RationalExponentPolynomial κ) := by
  constructor
  intro p hp
  apply Subtype.ext
  apply HahnSeries.ext
  funext q
  obtain ⟨n, hn⟩ := exists_nat_gt q
  have hmem : p ∈ (Ideal.span {t κ}) ^ n := by
    simpa using (SModEq.zero.mp (hp n))
  exact coeff_eq_zero_of_mem_span_t_pow κ p n q hn hmem

/-- `toSeries` sends `(t)^n` into `(t)^n` on the series ring. -/
theorem le_comap_pow_span_t (κ : Type u) [CommRing κ] (n : ℕ) :
    (Ideal.span {t κ}) ^ n ≤
      ((Ideal.span {RationalExponentSeries.t κ}) ^ n).comap (toSeries κ) := by
  apply Ideal.map_le_iff_le_comap.mp
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  have ht : toSeries κ (t κ) = RationalExponentSeries.t κ := Subtype.ext rfl
  rw [ht]

/-- Stagewise maps from the `t`-adic completion of the polynomial ring to the
quotients of the series ring. -/
def toAdicSeriesFamily (κ : Type u) [Field κ] (n : ℕ) :
    AdicCompletion (Ideal.span {t κ}) (RationalExponentPolynomial κ) →+*
      RationalExponentSeries κ ⧸ (Ideal.span {RationalExponentSeries.t κ}) ^ n :=
  (Ideal.quotientMap ((Ideal.span {RationalExponentSeries.t κ}) ^ n) (toSeries κ)
      (le_comap_pow_span_t κ n)).comp
    (AdicCompletion.evalₐ (Ideal.span {t κ}) n).toRingHom

private theorem factorPow_eval {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (hle : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  induction x using AdicCompletion.induction_on with
  | _ r =>
    simpa using AdicCompletion.Ideal.mk_eq_mk I hle r

/-- The family `toAdicSeriesFamily` is compatible with the inverse-limit
transition maps of the `t`-adic series ring. -/
theorem toAdicSeries_family_compat (κ : Type u) [Field κ] {m n : ℕ}
    (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {RationalExponentSeries.t κ}) hle).comp
        (toAdicSeriesFamily κ n) =
      toAdicSeriesFamily κ m := by
  ext x
  change Ideal.Quotient.factorPow (Ideal.span {RationalExponentSeries.t κ}) hle
      (Ideal.quotientMap _ (toSeries κ) (le_comap_pow_span_t κ n)
        (AdicCompletion.evalₐ (Ideal.span {t κ}) n x)) =
    Ideal.quotientMap _ (toSeries κ) (le_comap_pow_span_t κ m)
      (AdicCompletion.evalₐ (Ideal.span {t κ}) m x)
  rw [← factorPow_eval (Ideal.span {t κ}) hle x]
  generalize AdicCompletion.evalₐ (Ideal.span {t κ}) n x = a
  induction a using Quotient.inductionOn' with
  | h p => rfl

/-- Polynomials congruent modulo `(t)^n` have the same coefficients at exponents
strictly less than `n`. -/
theorem coeff_eq_of_sub_mem_span_t_pow (κ : Type u) [CommRing κ]
    (p r : RationalExponentPolynomial κ) (n : ℕ) (q : ℚ≥0) (hq : q < n)
    (hpr : p - r ∈ (Ideal.span {t κ}) ^ n) :
    (p : HahnSeries ℚ≥0 κ).coeff q = (r : HahnSeries ℚ≥0 κ).coeff q := by
  apply sub_eq_zero.mp
  exact coeff_eq_zero_of_mem_span_t_pow κ (p - r) n q hq hpr

/-- The coefficient at an exponent below `n` of a polynomial modulo `(t)^n`. -/
def coeffModPow (κ : Type u) [CommRing κ] (n : ℕ) (q : ℚ≥0) (hq : q < n)
    (x : RationalExponentPolynomial κ ⧸ (Ideal.span {t κ}) ^ n) : κ :=
  Quotient.liftOn' x (fun p => (p : HahnSeries ℚ≥0 κ).coeff q) (by
    intro p r hpr
    exact coeff_eq_of_sub_mem_span_t_pow κ p r n q hq
      (Ideal.Quotient.eq.mp (Quotient.sound' hpr)))

/-- On the class of a polynomial, the quotient coefficient is its coefficient. -/
theorem coeffModPow_mk (κ : Type u) [CommRing κ] (n : ℕ) (q : ℚ≥0)
    (hq : q < n) (p : RationalExponentPolynomial κ) :
    coeffModPow κ n q hq (Ideal.Quotient.mk ((Ideal.span {t κ}) ^ n) p) =
      (p : HahnSeries ℚ≥0 κ).coeff q := by
  rfl

/-- The coefficient of a `t`-adic completion element at exponent `q`, computed
from its quotient coordinate numbered `q.num + 1`. -/
def completionCoeff (κ : Type u) [CommRing κ]
    (x : AdicCompletion (Ideal.span {t κ}) (RationalExponentPolynomial κ))
    (q : ℚ≥0) : κ :=
  coeffModPow κ (q.num + 1) q (by
    have hden : (1 : ℚ≥0) ≤ q.den := by
      exact_mod_cast (Nat.succ_le_iff.mpr q.den_pos)
    calc
      q = q * 1 := (mul_one q).symm
      _ ≤ q * (q.den : ℚ≥0) := mul_le_mul_of_nonneg_left hden (zero_le : 0 ≤ q)
      _ = q.num := q.mul_den_eq_num
      _ < ((q.num + 1 : ℕ) : ℚ≥0) := by exact_mod_cast Nat.lt_succ_self q.num)
    (AdicCompletion.evalₐ (Ideal.span {t κ}) (q.num + 1) x)

/-- A completion coefficient can be computed at any quotient coordinate whose
index exceeds its exponent. -/
theorem completionCoeff_eq_coeffModPow (κ : Type u) [CommRing κ]
    (x : AdicCompletion (Ideal.span {t κ}) (RationalExponentPolynomial κ))
    (n : ℕ) (q : ℚ≥0) (hq : q < n) :
    completionCoeff κ x q =
      coeffModPow κ n q hq (AdicCompletion.evalₐ (Ideal.span {t κ}) n x) := by
  unfold completionCoeff
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (Ideal.span {t κ}) (max (q.num + 1) n) x)
  have hleft := factorPow_eval (Ideal.span {t κ}) (le_max_left (q.num + 1) n) x
  have hright := factorPow_eval (Ideal.span {t κ}) (le_max_right (q.num + 1) n) x
  rw [← hp] at hleft hright
  rw [← hleft, ← hright]
  rfl

-- These one-use assembly facts stay private. The compatibility option lets
-- the exposed ring homomorphism use them without publishing additional API.
set_option backward.privateInPublic true in
private theorem completionCoeff_support_finite (κ : Type u) [Field κ]
    (x : AdicCompletion (Ideal.span {t κ}) (RationalExponentPolynomial κ))
    (n : ℕ) :
    (Function.support (completionCoeff κ x) ∩ Set.Iic (n : ℚ≥0)).Finite := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (Ideal.span {t κ}) (n + 1) x)
  apply (mem_iff.mp p.property).subset
  intro q hq
  have hlt : q < ((n + 1 : ℕ) : ℚ≥0) :=
    lt_of_le_of_lt hq.2 (by exact_mod_cast Nat.lt_succ_self n)
  have hc := completionCoeff_eq_coeffModPow κ x (n + 1) q hlt
  rw [← hp, coeffModPow_mk] at hc
  change (p : HahnSeries ℚ≥0 κ).coeff q ≠ 0
  rw [← hc]
  exact hq.1

set_option backward.privateInPublic true in
private theorem completionCoeff_support_isPWO (κ : Type u) [Field κ]
    (x : AdicCompletion (Ideal.span {t κ}) (RationalExponentPolynomial κ)) :
    (Function.support (completionCoeff κ x)).IsPWO := by
  apply Set.IsWF.isPWO
  rw [Set.isWF_iff_no_descending_seq]
  intro f hf hmem
  obtain ⟨n, hn⟩ := exists_nat_gt (f 0)
  have hfinite : (Set.range f).Finite :=
    (completionCoeff_support_finite κ x n).subset (by
      rintro q ⟨m, rfl⟩
      exact ⟨hmem m, (hf.antitone (Nat.zero_le m)).trans hn.le⟩)
  exact Set.infinite_range_of_injective hf.injective hfinite

set_option backward.privateInPublic true in
private def completionHahn (κ : Type u) [Field κ]
    (x : AdicCompletion (Ideal.span {t κ}) (RationalExponentPolynomial κ)) :
    HahnSeries ℚ≥0 κ where
  coeff := completionCoeff κ x
  isPWO_support' := completionCoeff_support_isPWO κ x

set_option backward.privateInPublic true in
private theorem completionHahn_map_zero (κ : Type u) [Field κ] :
    completionHahn κ 0 = 0 := by
  ext q
  change completionCoeff κ 0 q = 0
  unfold completionCoeff
  rw [map_zero]
  rfl

set_option backward.privateInPublic true in
private theorem completionHahn_map_one (κ : Type u) [Field κ] :
    completionHahn κ 1 = 1 := by
  ext q
  change completionCoeff κ 1 q = (1 : HahnSeries ℚ≥0 κ).coeff q
  unfold completionCoeff
  rw [map_one]
  rfl

set_option backward.privateInPublic true in
private theorem completionHahn_map_add (κ : Type u) [Field κ]
    (x y : AdicCompletion (Ideal.span {t κ}) (RationalExponentPolynomial κ)) :
    completionHahn κ (x + y) = completionHahn κ x + completionHahn κ y := by
  ext q
  change completionCoeff κ (x + y) q = completionCoeff κ x q + completionCoeff κ y q
  unfold completionCoeff
  rw [map_add]
  generalize AdicCompletion.evalₐ (Ideal.span {t κ}) (q.num + 1) x = a
  generalize AdicCompletion.evalₐ (Ideal.span {t κ}) (q.num + 1) y = b
  induction a using Quotient.inductionOn' with
  | h p =>
    induction b using Quotient.inductionOn' with
    | h r => rfl

/-- A product coefficient uses only coefficients at smaller or equal nonnegative exponents. -/
private theorem coeff_mul_eq_of_coeff_eq_le {κ : Type u} [CommRing κ]
    (x x' y y' : HahnSeries ℚ≥0 κ) (q : ℚ≥0)
    (hx : ∀ a ≤ q, x.coeff a = x'.coeff a)
    (hy : ∀ b ≤ q, y.coeff b = y'.coeff b) :
    (x * y).coeff q = (x' * y').coeff q := by
  classical
  have left : ((x - x') * y).coeff q = 0 := by
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have heq := (Finset.mem_antidiagonal.mp hij).2.2
    have hle : ij.1 ≤ q := heq ▸
      le_add_of_nonneg_right (zero_le : (0 : ℚ≥0) ≤ ij.2)
    simp only [HahnSeries.coeff_sub, hx ij.1 hle, sub_self, zero_mul]
  have right : (x' * (y - y')).coeff q = 0 := by
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have heq := (Finset.mem_antidiagonal.mp hij).2.2
    have hle : ij.2 ≤ q := heq ▸
      le_add_of_nonneg_left (zero_le : (0 : ℚ≥0) ≤ ij.1)
    simp only [HahnSeries.coeff_sub, hy ij.2 hle, sub_self, mul_zero]
  rw [sub_mul, HahnSeries.coeff_sub] at left
  rw [mul_sub, HahnSeries.coeff_sub] at right
  exact (sub_eq_zero.mp left).trans (sub_eq_zero.mp right)

set_option backward.privateInPublic true in
private theorem completionHahn_map_mul (κ : Type u) [Field κ]
    (x y : AdicCompletion (Ideal.span {t κ}) (RationalExponentPolynomial κ)) :
    completionHahn κ (x * y) = completionHahn κ x * completionHahn κ y := by
  ext q
  obtain ⟨n, hn⟩ := exists_nat_gt q
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (Ideal.span {t κ}) n x)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (Ideal.span {t κ}) n y)
  change completionCoeff κ (x * y) q =
    (completionHahn κ x * completionHahn κ y).coeff q
  rw [completionCoeff_eq_coeffModPow κ (x * y) n q hn, map_mul, ← hp, ← hr]
  change ((p : HahnSeries ℚ≥0 κ) * (r : HahnSeries ℚ≥0 κ)).coeff q = _
  symm
  apply coeff_mul_eq_of_coeff_eq_le
  · intro a ha
    change completionCoeff κ x a = (p : HahnSeries ℚ≥0 κ).coeff a
    rw [completionCoeff_eq_coeffModPow κ x n a (ha.trans_lt hn), ← hp]
    rfl
  · intro b hb
    change completionCoeff κ y b = (r : HahnSeries ℚ≥0 κ).coeff b
    rw [completionCoeff_eq_coeffModPow κ y n b (hb.trans_lt hn), ← hr]
    rfl

-- The exposed map uses private coefficient assembly and proof laws so these
-- implementation declarations do not become public API.
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The canonical comparison from the `t`-adic completion of the polynomial
ring to rational-exponent series, reconstructed from quotient coefficients. -/
def toAdicSeries (κ : Type u) [Field κ] :
    AdicCompletion (Ideal.span {t κ}) (RationalExponentPolynomial κ) →+*
      RationalExponentSeries κ where
  toFun x := ⟨completionHahn κ x, completionCoeff_support_finite κ x⟩
  map_zero' := Subtype.ext (completionHahn_map_zero κ)
  map_one' := Subtype.ext (completionHahn_map_one κ)
  map_add' x y := Subtype.ext (completionHahn_map_add κ x y)
  map_mul' x y := Subtype.ext (completionHahn_map_mul κ x y)

/-- The coefficients of the canonical completion map are the coefficients
computed from the polynomial quotient coordinates. -/
theorem toAdicSeries_coeff (κ : Type u) [Field κ]
    (x : AdicCompletion (Ideal.span {t κ}) (RationalExponentPolynomial κ))
    (q : ℚ≥0) :
    (toAdicSeries κ x : HahnSeries ℚ≥0 κ).coeff q = completionCoeff κ x q := by
  rfl

/-- Reduction of the canonical completion map modulo `(t)^n` is the canonical
stagewise map induced by the polynomial inclusion. -/
theorem toAdicSeries_eval (κ : Type u) [Field κ] (n : ℕ) :
    (Ideal.Quotient.mk ((Ideal.span {RationalExponentSeries.t κ}) ^ n)).comp
        (toAdicSeries κ) = toAdicSeriesFamily κ n :=
  sorry

/-- `toAdicSeries` extends `toSeries` along the canonical map to the `t`-adic
completion. -/
theorem toAdicSeries_comp_of (κ : Type u) [Field κ] :
    (toAdicSeries κ).comp
        (algebraMap (RationalExponentPolynomial κ)
          (AdicCompletion (Ideal.span {t κ}) (RationalExponentPolynomial κ))) =
      toSeries κ := by
  ext p q
  change completionCoeff κ (algebraMap (RationalExponentPolynomial κ)
      (AdicCompletion (Ideal.span {t κ}) (RationalExponentPolynomial κ)) p) q =
    (p : HahnSeries ℚ≥0 κ).coeff q
  unfold completionCoeff
  rw [show algebraMap (RationalExponentPolynomial κ)
      (AdicCompletion (Ideal.span {t κ}) (RationalExponentPolynomial κ)) p =
      AdicCompletion.of (Ideal.span {t κ}) (RationalExponentPolynomial κ) p from rfl,
    AdicCompletion.evalₐ_of]
  rfl

/-- The augmentation ideal consists of polynomials with zero constant term. -/
def augmentationIdeal (κ : Type u) [CommRing κ] : Ideal (RationalExponentPolynomial κ) :=
  RingHom.ker (constantCoeff κ)

/-- Membership in the augmentation ideal is vanishing of the constant term. -/
theorem mem_augmentationIdeal_iff (κ : Type u) [CommRing κ]
    (a : RationalExponentPolynomial κ) :
    a ∈ augmentationIdeal κ ↔ constantCoeff κ a = 0 :=
  by simp [augmentationIdeal]

/-- The constant-term map vanishes on its kernel. -/
theorem constantCoeff_eq_zero_of_mem_augmentationIdeal (κ : Type u) [Field κ]
    (a : RationalExponentPolynomial κ) (ha : a ∈ augmentationIdeal κ) :
    constantCoeff κ a = 0 :=
  by exact (mem_augmentationIdeal_iff κ a).mp ha

/-- The augmentation ideal is a maximal ideal when `κ` is a field. -/
instance instIsMaximal (κ : Type u) [Field κ] :
    (augmentationIdeal κ).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective (constantCoeff κ)
  intro a
  refine ⟨ofConstant κ a, ?_⟩
  exact DFunLike.congr_fun (constantCoeff_comp_ofConstant κ) a

/-- The residue map of the augmentation-adic completion, sending a compatible family
to the constant term of its first coordinate. -/
def constantCoeffResidue (κ : Type u) [Field κ] :
    AdicCompletion (augmentationIdeal κ)
      (RationalExponentPolynomial κ) →+* κ :=
  (Ideal.Quotient.lift (augmentationIdeal κ)
      (constantCoeff κ) (constantCoeff_eq_zero_of_mem_augmentationIdeal κ)).comp
    (AdicCompletion.evalOneₐ (augmentationIdeal κ)).toRingHom

/-- The finite-support polynomial union is not a local ring. -/
theorem not_isLocalRing (κ : Type u) [Field κ] :
    ¬ IsLocalRing (RationalExponentPolynomial κ) :=
  sorry

/-- The finite-support polynomial union is not a valuation ring. -/
theorem not_valuationRing (κ : Type u) [Field κ] :
    ¬ ValuationRing (RationalExponentPolynomial κ) := by
  intro h
  letI := h
  exact not_isLocalRing κ inferInstance

/-- The canonical comparison from the principal-adic completion to the
radical-adic completion of the rational-exponent polynomial ring is not bijective. -/
theorem not_bijective_mapOfRadical (κ : Type u) [Field κ] :
    ¬ Function.Bijective
      (AdicCompletion.comparisonRingHomOfPowLe
        (Ideal.span {t κ}) (Ideal.span {t κ}).radical 1
        (by simpa only [pow_one] using (Ideal.span {t κ}).le_radical)) :=
  sorry

/-- The radical of the ideal generated by the exponent-one monomial is the
augmentation ideal. -/
theorem radical_span_t_eq_augmentationIdeal (κ : Type u) [Field κ] :
    (Ideal.span {t κ}).radical = augmentationIdeal κ :=
  sorry

/-- The augmentation ideal of the rational-exponent polynomial ring is idempotent. -/
theorem augmentationIdeal_sq_eq (κ : Type u) [Field κ] :
    augmentationIdeal κ ^ 2 = augmentationIdeal κ :=
  sorry

/-- The canonical constant-term residue map identifies the augmentation-adic
completion with the coefficient field. -/
theorem bijective_constantCoeffResidue (κ : Type u) [Field κ] :
    Function.Bijective (constantCoeffResidue κ) :=
  sorry

/-- The canonical map from the principal-adic completion to rational-exponent
series is bijective. -/
theorem toAdicSeries_bijective (κ : Type u) [Field κ] :
    Function.Bijective (toAdicSeries κ) :=
  sorry

/-- The canonical map from rational-exponent polynomials to their completion
at the exponent-one monomial is injective. -/
theorem of_span_t_injective (κ : Type u) [Field κ] :
    Function.Injective
      (AdicCompletion.of (Ideal.span {t κ}) (RationalExponentPolynomial κ)) := by
  exact AdicCompletion.of_injective _ _

end RationalExponentPolynomial
