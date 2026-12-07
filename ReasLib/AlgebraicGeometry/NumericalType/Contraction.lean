module

public import ReasLib.AlgebraicGeometry.NumericalType
public import ReasLib.AlgebraicGeometry.NumericalType.MinusOneIndex
public import ReasLib.AlgebraicGeometry.NumericalType.Genus
public import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace NumericalType

private theorem contraction_weight_half_even {v w : ℕ} {a : ℤ}
    (hv : (v : ℤ) ∣ a) (hw : (w : ℤ) ∣ a)
    (he : Even (a / (w : ℤ))) (ho : Odd (a / (v : ℤ))) : Even v := by
  have ha : Even a := by
    rw [← Int.ediv_mul_cancel hw]
    exact he.mul_right _
  have hv' : Even (v : ℤ) := by
    have hmul : Even (a / (v : ℤ) * (v : ℤ)) := by
      rwa [Int.ediv_mul_cancel hv]
    rcases Int.even_mul.mp hmul with h | h
    · exact False.elim (Int.not_even_iff_odd.mpr ho h)
    · exact h
  exact_mod_cast hv'

private theorem contraction_weight_pos_dvd (v w : ℕ) (a : ℤ)
    (hvpos : 0 < v) (hv : (v : ℤ) ∣ a) (hw : (w : ℤ) ∣ a) :
    let v' := if Even (a / (w : ℤ)) ∧ Odd (a / (v : ℤ)) then v / 2 else v
    0 < v' ∧ (v' : ℤ) ∣ (v : ℤ) := by
  dsimp only
  split_ifs with h
  · obtain ⟨c, hc⟩ := contraction_weight_half_even hv hw h.1 h.2
    have hhalf : v / 2 = c := by omega
    rw [hhalf]
    refine ⟨by omega, 2, ?_⟩
    exact_mod_cast (show v = c * 2 by omega)
  · exact ⟨hvpos, dvd_rfl⟩

private theorem contraction_intersection_mul (x a b w : ℤ) (hb : w ∣ b) :
    (x - a * b / (-w)) * w = x * w + a * b := by
  rw [Int.ediv_neg, sub_neg_eq_add, add_mul,
    Int.ediv_mul_cancel (dvd_mul_of_dvd_right hb a)]

private theorem contraction_sum_split {α : Type*} [AddCommMonoid α]
    (T : NumericalType) (e : Fin (T.n - 1 + 1) ≃ Fin T.n) (f : Fin T.n → α) :
    (∑ j, f j) = (∑ j : Fin (T.n - 1), f (e j.castSucc)) +
      f (e (Fin.last (T.n - 1))) := by
  rw [← e.sum_comp f, Fin.sum_univ_castSucc]

private theorem contraction_genus_arithmetic (v w g : ℕ) (a : ℤ)
    (hvpos : 0 < v) (hwpos : 0 < w) (ha0 : 0 ≤ a)
    (hv : (v : ℤ) ∣ a) (hw : (w : ℤ) ∣ a) :
    let v' := if Even (a / (w : ℤ)) ∧ Odd (a / (v : ℤ)) then v / 2 else v
    let z := ((v : ℤ) / (v' : ℤ)) * ((g : ℤ) - 1) + 1 +
      (a ^ 2 - (w : ℤ) * a) / (2 * (v' : ℤ) * (w : ℤ))
    0 ≤ z ∧ 2 * (v' : ℤ) * (w : ℤ) * (z - 1) =
      2 * (v : ℤ) * (w : ℤ) * ((g : ℤ) - 1) + (a ^ 2 - (w : ℤ) * a) := by
  let q : ℤ := a / (w : ℤ)
  let r : ℤ := a / (v : ℤ)
  have hvZ : (0 : ℤ) < v := by exact_mod_cast hvpos
  have hwZ : (0 : ℤ) < w := by exact_mod_cast hwpos
  have hgZ : (0 : ℤ) ≤ g := by exact_mod_cast Nat.zero_le g
  have hq0 : 0 ≤ q := Int.ediv_nonneg ha0 hwZ.le
  have hr0 : 0 ≤ r := Int.ediv_nonneg ha0 hvZ.le
  have haq : a = (w : ℤ) * q := by
    dsimp only [q]
    rw [mul_comm, Int.ediv_mul_cancel hw]
  have har : a = (v : ℤ) * r := by
    dsimp only [r]
    rw [mul_comm, Int.ediv_mul_cancel hv]
  have hnum : a ^ 2 - (w : ℤ) * a = (v : ℤ) * (w : ℤ) * (r * (q - 1)) := by
    calc
      _ = a * (a - (w : ℤ)) := by ring
      _ = ((v : ℤ) * r) * ((w : ℤ) * q - (w : ℤ)) := by rw [← har, ← haq]
      _ = _ := by ring
  dsimp only
  split_ifs with h
  · obtain ⟨c, hc⟩ := contraction_weight_half_even hv hw h.1 h.2
    have hhalf : v / 2 = c := by omega
    have hvc : (v : ℤ) = (c : ℤ) * 2 := by exact_mod_cast (show v = c * 2 by omega)
    have hcZ : (0 : ℤ) < c := by omega
    have hratio : (v : ℤ) / (c : ℤ) = 2 := by
      rw [hvc, Int.mul_ediv_cancel_left _ hcZ.ne']
    have hnumhalf : a ^ 2 - (w : ℤ) * a =
        (2 * (c : ℤ) * (w : ℤ)) * (r * (q - 1)) := by rw [hnum, hvc]; ring
    have hden : 2 * (c : ℤ) * (w : ℤ) ≠ 0 := by positivity
    have hcorr : (a ^ 2 - (w : ℤ) * a) / (2 * (c : ℤ) * (w : ℤ)) = r * (q - 1) := by
      rw [hnumhalf, Int.mul_ediv_cancel_left _ hden]
    have hr1 : 1 ≤ r := by obtain ⟨d, hd⟩ := h.2; change r = 2 * d + 1 at hd; omega
    have haPos : 0 < a := by rw [har]; exact mul_pos hvZ (by omega)
    have hqPos : 0 < q := by nlinarith [haq]
    have hq2 : 2 ≤ q := by obtain ⟨d, hd⟩ := h.1; change q = d + d at hd; omega
    have ht1 : 1 ≤ r * (q - 1) := by nlinarith
    rw [hhalf, hratio, hcorr]
    constructor
    · nlinarith
    · rw [hnumhalf, hvc]; ring
  · have he : Even (r * (q - 1)) := by
      by_cases hq : Even q
      · have hr : Even r := Int.not_odd_iff_even.mp (fun hr ↦ h ⟨hq, hr⟩)
        exact hr.mul_right _
      · obtain ⟨d, hd⟩ := Int.not_even_iff_odd.mp hq
        have hpred : Even (q - 1) := ⟨d, by omega⟩
        exact hpred.mul_left r
    obtain ⟨b, hb⟩ := he
    have hnumfull : a ^ 2 - (w : ℤ) * a = (2 * (v : ℤ) * (w : ℤ)) * b := by
      rw [hnum, hb]; ring
    have hden : 2 * (v : ℤ) * (w : ℤ) ≠ 0 := by positivity
    have hcorr : (a ^ 2 - (w : ℤ) * a) / (2 * (v : ℤ) * (w : ℤ)) = b := by
      rw [hnumfull, Int.mul_ediv_cancel_left _ hden]
    have ht0 : 0 ≤ r * (q - 1) := by
      by_cases hq : q = 0
      · have ha : a = 0 := by rw [haq, hq, mul_zero]
        have hr : r = 0 := by dsimp only [r]; rw [ha, Int.zero_ediv]
        simp only [hr, zero_mul, le_refl]
      · exact mul_nonneg hr0 (by omega)
    have hb0 : 0 ≤ b := by omega
    rw [Int.ediv_self hvZ.ne', hcorr]
    constructor
    · omega
    · rw [hnumfull]; ring


private theorem contraction_twice_genus (T : NumericalType) :
    2 * T.genus = 2 + ∑ i, (T.multiplicity i : ℤ) *
      (2 * (T.weight i : ℤ) * ((T.componentGenus i : ℤ) - 1) - T.intersection i i) := by
  have hdiv := Int.ediv_mul_cancel (even_iff_two_dvd.mp (multiplicityDiagonalSum_even T))
  have hs : (∑ i, (T.multiplicity i : ℤ) *
      (2 * (T.weight i : ℤ) * ((T.componentGenus i : ℤ) - 1) - T.intersection i i)) =
      2 * (∑ i, (T.multiplicity i : ℤ) * (T.weight i : ℤ) *
          ((T.componentGenus i : ℤ) - 1)) -
        (∑ i, (T.multiplicity i : ℤ) * T.intersection i i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [genus_def, hs]
  linarith


/-- Contract a numerical type along a chosen final `(-1)`-index. -/
public def contractMinusOne (T : NumericalType)
    (e : Fin (T.n - 1 + 1) ≃ Fin T.n)
    (hminus : IsMinusOneIndex T.componentGenus T.weight T.intersection
      (e (Fin.last (T.n - 1)))) : NumericalType :=
  let k : Fin T.n := e (Fin.last (T.n - 1))
  let w' : Fin (T.n - 1) → ℕ := fun i ↦
    if Even (T.intersection (e i.castSucc) k / (T.weight k : ℤ)) ∧
        Odd (T.intersection (e i.castSucc) k /
          (T.weight (e i.castSucc) : ℤ)) then
      T.weight (e i.castSucc) / 2
    else
      T.weight (e i.castSucc)
  let a' : Matrix (Fin (T.n - 1)) (Fin (T.n - 1)) ℤ := fun i j ↦
    T.intersection (e i.castSucc) (e j.castSucc) -
      T.intersection (e i.castSucc) k * T.intersection (e j.castSucc) k /
        T.intersection k k
  let g' : Fin (T.n - 1) → ℕ := fun i ↦
    Int.toNat <|
      ((T.weight (e i.castSucc) : ℤ) / (w' i : ℤ)) *
          ((T.componentGenus (e i.castSucc) : ℤ) - 1) + 1 +
        (T.intersection (e i.castSucc) k ^ 2 -
            (T.weight k : ℤ) * T.intersection (e i.castSucc) k) /
          (2 * (w' i : ℤ) * (T.weight k : ℤ))
  { n := T.n - 1
    n_pos := by
      have hn : 1 < T.n := by
        by_contra h
        have hn1 : T.n = 1 := by have := T.n_pos; omega
        have hall : ∀ j : Fin T.n, j = k := by
          intro j
          apply Fin.ext
          have := j.isLt
          have := k.isLt
          omega
        have hrow := T.rowSum_eq_zero k
        simp_rw [hall] at hrow
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hn1,
          one_smul] at hrow
        rw [hminus.diag_eq_neg_weight] at hrow
        have hw : (0 : ℤ) < T.weight k := by exact_mod_cast T.weight_pos k
        have hm : (0 : ℤ) < T.multiplicity k := by
          exact_mod_cast T.multiplicity_pos k
        nlinarith
      omega
    multiplicity := fun i ↦ T.multiplicity (e i.castSucc)
    intersection := a'
    weight := w'
    componentGenus := g'
    multiplicity_pos := fun i ↦ T.multiplicity_pos (e i.castSucc)
    weight_pos := by
      intro i
      exact (contraction_weight_pos_dvd _ _ _ (T.weight_pos _) (T.weight_dvd _ _)
        (by rw [T.symmetric]; exact T.weight_dvd _ _)).1
    symmetric := by
      intro i j
      dsimp only [a']
      rw [T.symmetric (e i.castSucc) (e j.castSucc),
        mul_comm (T.intersection (e i.castSucc) k) (T.intersection (e j.castSucc) k)]
    offDiagonal_nonnegative := by
      intro i j hij
      have hi : e i.castSucc ≠ k := by
        intro h
        exact Fin.castSucc_ne_last i (e.injective h)
      have hj : e j.castSucc ≠ k := by
        intro h
        exact Fin.castSucc_ne_last j (e.injective h)
      have hij' : e i.castSucc ≠ e j.castSucc := by
        intro h
        exact hij (Fin.castSucc_injective _ (e.injective h))
      have hp := mul_nonneg (T.offDiagonal_nonnegative _ _ hi)
        (T.offDiagonal_nonnegative _ _ hj)
      have hd := Int.ediv_nonneg hp
        (show (0 : ℤ) ≤ (T.weight k : ℤ) by exact_mod_cast (T.weight_pos k).le)
      dsimp only [a']
      rw [hminus.diag_eq_neg_weight, Int.ediv_neg, sub_neg_eq_add]
      exact add_nonneg (T.offDiagonal_nonnegative _ _ hij') hd
    connected := by
      classical
      intro I hI hIproper
      by_contra h
      have hw : (0 : ℤ) < T.weight k := by exact_mod_cast T.weight_pos k
      have hcross (i : Fin (T.n - 1)) (hi : i ∈ I)
          (j : Fin (T.n - 1)) (hj : j ∉ I) :
          T.intersection (e i.castSucc) (e j.castSucc) = 0 ∧
            T.intersection (e i.castSucc) k * T.intersection (e j.castSucc) k = 0 := by
        have hij : i ≠ j := by intro hij; exact hj (hij ▸ hi)
        have hij' : e i.castSucc ≠ e j.castSucc := by
          intro heq
          exact hij (Fin.castSucc_injective _ (e.injective heq))
        have hi' : e i.castSucc ≠ k := by
          intro heq
          exact Fin.castSucc_ne_last i (e.injective heq)
        have hj' : e j.castSucc ≠ k := by
          intro heq
          exact Fin.castSucc_ne_last j (e.injective heq)
        have hzero : a' i j = 0 := by
          by_contra hne
          exact h ⟨i, hi, j, hj, hne⟩
        have hmul : a' i j * (T.weight k : ℤ) =
            T.intersection (e i.castSucc) (e j.castSucc) * (T.weight k : ℤ) +
              T.intersection (e i.castSucc) k * T.intersection (e j.castSucc) k := by
          dsimp only [a']
          rw [hminus.diag_eq_neg_weight]
          exact contraction_intersection_mul _ _ _ _
            (by rw [T.symmetric]; exact T.weight_dvd _ _)
        have ha := T.offDiagonal_nonnegative _ _ hij'
        have hp := mul_nonneg (T.offDiagonal_nonnegative _ _ hi')
          (T.offDiagonal_nonnegative _ _ hj')
        rw [hzero, zero_mul] at hmul
        have ha0 : T.intersection (e i.castSucc) (e j.castSucc) = 0 := by nlinarith
        exact ⟨ha0, by simpa only [ha0, zero_mul, zero_add] using hmul.symm⟩
      have impossibleCut (J : Set (Fin (T.n - 1))) (hJ : J.Nonempty)
          (hzero : ∀ i ∈ J, ∀ j ∉ J, T.intersection (e i.castSucc) (e j.castSucc) = 0)
          (hkzero : ∀ i ∈ J, T.intersection (e i.castSucc) k = 0) : False := by
        let S : Set (Fin T.n) := (fun i : Fin (T.n - 1) ↦ e i.castSucc) '' J
        have hS : S.Nonempty := by
          obtain ⟨i, hi⟩ := hJ
          exact ⟨e i.castSucc, i, hi, rfl⟩
        have hkS : k ∉ S := by
          rintro ⟨i, hi, hik⟩
          exact Fin.castSucc_ne_last i (e.injective hik)
        have hSproper : S ≠ Set.univ := by
          intro heq
          exact hkS (heq.symm ▸ Set.mem_univ k)
        obtain ⟨x, ⟨i, hi, rfl⟩, y, hy, hxy⟩ := T.connected S hS hSproper
        obtain ⟨z, rfl⟩ := e.surjective y
        by_cases hz : z = Fin.last (T.n - 1)
        · subst z
          exact hxy (hkzero i hi)
        · have hzlt : z.val < T.n - 1 := by
            have hzv : z.val ≠ T.n - 1 := fun hv ↦ hz (Fin.ext hv)
            have := z.isLt
            omega
          let j : Fin (T.n - 1) := ⟨z.val, hzlt⟩
          have hzj : z = j.castSucc := Fin.ext rfl
          have hj : j ∉ J := by
            intro hj
            exact hy ⟨j, hj, congrArg e hzj.symm⟩
          apply hxy
          rw [hzj]
          exact hzero i hi j hj
      by_cases hex : ∃ i ∈ I, T.intersection (e i.castSucc) k ≠ 0
      · obtain ⟨i, hi, hik⟩ := hex
        obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
          by_contra hn
          apply hIproper
          ext j
          constructor
          · intro _; trivial
          · intro _
            by_contra hj
            exact hn ⟨j, hj⟩
        apply impossibleCut Iᶜ ⟨j, hj⟩
        · intro x hx y hy
          have hyI : y ∈ I := by simpa only [Set.mem_compl_iff, not_not] using hy
          rw [T.symmetric]
          exact (hcross y hyI x hx).1
        · intro x hx
          exact (mul_eq_zero.mp (hcross i hi x hx).2).resolve_left hik
      · apply impossibleCut I hI
        · intro i hi j hj
          exact (hcross i hi j hj).1
        · intro i hi
          by_contra hik
          exact hex ⟨i, hi, hik⟩
    rowSum_eq_zero := by
      intro i
      have hw : (T.weight k : ℤ) ≠ 0 := by exact_mod_cast (T.weight_pos k).ne'
      have hrowi := T.rowSum_eq_zero (e i.castSucc)
      rw [contraction_sum_split T e] at hrowi
      have hrowk := T.rowSum_eq_zero k
      rw [contraction_sum_split T e] at hrowk
      rw [hminus.diag_eq_neg_weight] at hrowk
      have hcol : (∑ j : Fin (T.n - 1),
          T.intersection (e j.castSucc) k * (T.multiplicity (e j.castSucc) : ℤ)) =
          (T.weight k : ℤ) * (T.multiplicity k : ℤ) := by
        have heq : (∑ j : Fin (T.n - 1),
            T.intersection (e j.castSucc) k * (T.multiplicity (e j.castSucc) : ℤ)) =
            ∑ j : Fin (T.n - 1),
              T.intersection k (e j.castSucc) * (T.multiplicity (e j.castSucc) : ℤ) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [T.symmetric]
        rw [← heq] at hrowk
        linarith
      apply mul_right_cancel₀ hw
      rw [zero_mul, Finset.sum_mul]
      calc
        (∑ j : Fin (T.n - 1), a' i j * (T.multiplicity (e j.castSucc) : ℤ) *
            (T.weight k : ℤ)) =
            (∑ j : Fin (T.n - 1), T.intersection (e i.castSucc) (e j.castSucc) *
              (T.multiplicity (e j.castSucc) : ℤ)) * (T.weight k : ℤ) +
            T.intersection (e i.castSucc) k *
              (∑ j : Fin (T.n - 1), T.intersection (e j.castSucc) k *
                (T.multiplicity (e j.castSucc) : ℤ)) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          have hmul : a' i j * (T.weight k : ℤ) =
              T.intersection (e i.castSucc) (e j.castSucc) * (T.weight k : ℤ) +
                T.intersection (e i.castSucc) k * T.intersection (e j.castSucc) k := by
            dsimp only [a']
            rw [hminus.diag_eq_neg_weight]
            exact contraction_intersection_mul _ _ _ _
              (by rw [T.symmetric]; exact T.weight_dvd _ _)
          calc
            _ = (a' i j * (T.weight k : ℤ)) *
                (T.multiplicity (e j.castSucc) : ℤ) := by ring
            _ = _ := by rw [hmul]; ring
        _ = 0 := by
          have hi : (∑ j : Fin (T.n - 1),
              T.intersection (e i.castSucc) (e j.castSucc) *
                (T.multiplicity (e j.castSucc) : ℤ)) =
              -T.intersection (e i.castSucc) k * (T.multiplicity k : ℤ) := by
            linarith
          rw [hi, hcol]
          ring
    weight_dvd := by
      intro i j
      have hwi : (w' i : ℤ) ∣ (T.weight (e i.castSucc) : ℤ) :=
        (contraction_weight_pos_dvd _ _ _ (T.weight_pos _) (T.weight_dvd _ _)
          (by rw [T.symmetric]; exact T.weight_dvd _ _)).2
      have hbase := dvd_trans hwi (T.weight_dvd (e i.castSucc) (e j.castSucc))
      have hia := dvd_trans hwi (T.weight_dvd (e i.castSucc) k)
      have hkj : (T.weight k : ℤ) ∣ T.intersection (e j.castSucc) k := by
        rw [T.symmetric]
        exact T.weight_dvd _ _
      dsimp only [a']
      apply dvd_sub hbase
      rw [hminus.diag_eq_neg_weight, Int.ediv_neg, Int.mul_ediv_assoc _ hkj]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left hia _) }


/-- Contracting a numerical type along a chosen `(-1)`-index decreases its number of indices by one. -/
public theorem contractMinusOne_n (T : NumericalType)
    (e : Fin (T.n - 1 + 1) ≃ Fin T.n)
    (hminus : IsMinusOneIndex T.componentGenus T.weight T.intersection
      (e (Fin.last (T.n - 1)))) :
    (contractMinusOne T e hminus).n = T.n - 1 := rfl

/-- Contraction preserves the multiplicities at the retained indices. -/
public theorem contractMinusOne_multiplicity (T : NumericalType)
    (e : Fin (T.n - 1 + 1) ≃ Fin T.n)
    (hminus : IsMinusOneIndex T.componentGenus T.weight T.intersection
      (e (Fin.last (T.n - 1)))) (i : Fin (T.n - 1)) :
    (contractMinusOne T e hminus).multiplicity i = T.multiplicity (e i.castSucc) := rfl

/-- The intersection matrix of a contracted numerical type is the Schur complement of the exceptional diagonal entry. -/
public theorem contractMinusOne_intersection (T : NumericalType)
    (e : Fin (T.n - 1 + 1) ≃ Fin T.n)
    (hminus : IsMinusOneIndex T.componentGenus T.weight T.intersection
      (e (Fin.last (T.n - 1)))) (i j : Fin (T.n - 1)) :
    (contractMinusOne T e hminus).intersection i j =
      T.intersection (e i.castSucc) (e j.castSucc) -
        T.intersection (e i.castSucc) (e (Fin.last (T.n - 1))) *
            T.intersection (e j.castSucc) (e (Fin.last (T.n - 1))) /
          T.intersection (e (Fin.last (T.n - 1))) (e (Fin.last (T.n - 1))) := rfl

/-- A retained weight is halved precisely when its intersection with the exceptional index divided by the exceptional weight is even and divided by the retained weight is odd. -/
public theorem contractMinusOne_weight (T : NumericalType)
    (e : Fin (T.n - 1 + 1) ≃ Fin T.n)
    (hminus : IsMinusOneIndex T.componentGenus T.weight T.intersection
      (e (Fin.last (T.n - 1)))) (i : Fin (T.n - 1)) :
    (contractMinusOne T e hminus).weight i =
      if Even (T.intersection (e i.castSucc) (e (Fin.last (T.n - 1))) /
          (T.weight (e (Fin.last (T.n - 1))) : ℤ)) ∧
          Odd (T.intersection (e i.castSucc) (e (Fin.last (T.n - 1))) /
            (T.weight (e i.castSucc) : ℤ)) then
        T.weight (e i.castSucc) / 2
      else
        T.weight (e i.castSucc) := rfl

/-- The component genus after contraction is given by the integer formula involving the retained weight, exceptional weight, and exceptional intersection. -/
public theorem contractMinusOne_componentGenus (T : NumericalType)
    (e : Fin (T.n - 1 + 1) ≃ Fin T.n)
    (hminus : IsMinusOneIndex T.componentGenus T.weight T.intersection
      (e (Fin.last (T.n - 1)))) (i : Fin (T.n - 1)) :
    ((contractMinusOne T e hminus).componentGenus i : ℤ) =
      ((T.weight (e i.castSucc) : ℤ) /
          ((contractMinusOne T e hminus).weight i : ℤ)) *
          ((T.componentGenus (e i.castSucc) : ℤ) - 1) + 1 +
        (T.intersection (e i.castSucc) (e (Fin.last (T.n - 1))) ^ 2 -
            (T.weight (e (Fin.last (T.n - 1))) : ℤ) *
              T.intersection (e i.castSucc) (e (Fin.last (T.n - 1)))) /
          (2 * ((contractMinusOne T e hminus).weight i : ℤ) *
            (T.weight (e (Fin.last (T.n - 1))) : ℤ)) := by
  have hi : e i.castSucc ≠ e (Fin.last (T.n - 1)) := by
    intro h
    exact Fin.castSucc_ne_last i (e.injective h)
  exact Int.toNat_of_nonneg
    (contraction_genus_arithmetic _ _ _ _ (T.weight_pos _) (T.weight_pos _)
      (T.offDiagonal_nonnegative _ _ hi) (T.weight_dvd _ _)
      (by rw [T.symmetric]; exact T.weight_dvd _ _)).1

/-- Contracting a numerical type along a `(-1)`-index preserves its total genus. -/
public theorem contractMinusOne_genus (T : NumericalType)
    (e : Fin (T.n - 1 + 1) ≃ Fin T.n)
    (hminus : IsMinusOneIndex T.componentGenus T.weight T.intersection
      (e (Fin.last (T.n - 1)))) :
    T.genus = (contractMinusOne T e hminus).genus := by
  let k : Fin T.n := e (Fin.last (T.n - 1))
  have hw : (T.weight k : ℤ) ≠ 0 := by exact_mod_cast (T.weight_pos k).ne'
  have hlocal (i : Fin (T.n - 1)) :
      2 * ((contractMinusOne T e hminus).weight i : ℤ) *
          (((contractMinusOne T e hminus).componentGenus i : ℤ) - 1) -
          (contractMinusOne T e hminus).intersection i i =
        2 * (T.weight (e i.castSucc) : ℤ) *
            ((T.componentGenus (e i.castSucc) : ℤ) - 1) -
          T.intersection (e i.castSucc) k - T.intersection (e i.castSucc) (e i.castSucc) := by
    have hi : e i.castSucc ≠ k := by
      intro h
      exact Fin.castSucc_ne_last i (e.injective h)
    have hd : (T.weight k : ℤ) ∣ T.intersection (e i.castSucc) k := by
      rw [T.symmetric]
      exact T.weight_dvd _ _
    have hf : 2 * ((contractMinusOne T e hminus).weight i : ℤ) * (T.weight k : ℤ) *
        (((contractMinusOne T e hminus).componentGenus i : ℤ) - 1) =
        2 * (T.weight (e i.castSucc) : ℤ) * (T.weight k : ℤ) *
          ((T.componentGenus (e i.castSucc) : ℤ) - 1) +
          (T.intersection (e i.castSucc) k ^ 2 -
            (T.weight k : ℤ) * T.intersection (e i.castSucc) k) := by
      rw [contractMinusOne_componentGenus]
      exact (contraction_genus_arithmetic _ _ _ _ (T.weight_pos _) (T.weight_pos _)
        (T.offDiagonal_nonnegative _ _ hi) (T.weight_dvd _ _) hd).2
    have hinter : (contractMinusOne T e hminus).intersection i i * (T.weight k : ℤ) =
        T.intersection (e i.castSucc) (e i.castSucc) * (T.weight k : ℤ) +
          T.intersection (e i.castSucc) k ^ 2 := by
      rw [contractMinusOne_intersection, hminus.diag_eq_neg_weight, Int.ediv_neg,
        sub_neg_eq_add, add_mul,
        Int.ediv_mul_cancel (dvd_mul_of_dvd_right hd (T.intersection (e i.castSucc) k))]
      ring
    apply mul_right_cancel₀ hw
    calc
      _ = 2 * ((contractMinusOne T e hminus).weight i : ℤ) * (T.weight k : ℤ) *
            (((contractMinusOne T e hminus).componentGenus i : ℤ) - 1) -
          (contractMinusOne T e hminus).intersection i i * (T.weight k : ℤ) := by ring
      _ = _ := by rw [hf, hinter]; ring
  have hrowk := T.rowSum_eq_zero k
  rw [contraction_sum_split T e, hminus.diag_eq_neg_weight] at hrowk
  have hcol : (∑ j : Fin (T.n - 1), T.intersection (e j.castSucc) k *
      (T.multiplicity (e j.castSucc) : ℤ)) =
      (T.weight k : ℤ) * (T.multiplicity k : ℤ) := by
    have heq : (∑ j : Fin (T.n - 1), T.intersection (e j.castSucc) k *
        (T.multiplicity (e j.castSucc) : ℤ)) =
        ∑ j : Fin (T.n - 1), T.intersection k (e j.castSucc) *
          (T.multiplicity (e j.castSucc) : ℤ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [T.symmetric]
    rw [← heq] at hrowk
    linarith
  have hsum : (∑ i : Fin (T.n - 1), (T.multiplicity (e i.castSucc) : ℤ) *
        (2 * (T.weight (e i.castSucc) : ℤ) *
          ((T.componentGenus (e i.castSucc) : ℤ) - 1) -
          T.intersection (e i.castSucc) k - T.intersection (e i.castSucc) (e i.castSucc))) =
      (∑ i : Fin (T.n - 1), (T.multiplicity (e i.castSucc) : ℤ) *
        (2 * (T.weight (e i.castSucc) : ℤ) *
          ((T.componentGenus (e i.castSucc) : ℤ) - 1) -
          T.intersection (e i.castSucc) (e i.castSucc))) -
        (T.weight k : ℤ) * (T.multiplicity k : ℤ) := by
    calc
      _ = (∑ i : Fin (T.n - 1), (T.multiplicity (e i.castSucc) : ℤ) *
        (2 * (T.weight (e i.castSucc) : ℤ) *
          ((T.componentGenus (e i.castSucc) : ℤ) - 1) -
          T.intersection (e i.castSucc) (e i.castSucc))) -
        ∑ i : Fin (T.n - 1), T.intersection (e i.castSucc) k *
          (T.multiplicity (e i.castSucc) : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hcol]
  have hgenus : 2 * T.genus = 2 * (contractMinusOne T e hminus).genus := by
    rw [contraction_twice_genus T, contraction_twice_genus (contractMinusOne T e hminus)]
    have hc : (∑ i, ((contractMinusOne T e hminus).multiplicity i : ℤ) *
        (2 * ((contractMinusOne T e hminus).weight i : ℤ) *
          (((contractMinusOne T e hminus).componentGenus i : ℤ) - 1) -
          (contractMinusOne T e hminus).intersection i i)) =
        ∑ i : Fin (T.n - 1), (T.multiplicity (e i.castSucc) : ℤ) *
          (2 * (T.weight (e i.castSucc) : ℤ) *
            ((T.componentGenus (e i.castSucc) : ℤ) - 1) -
            T.intersection (e i.castSucc) k -
            T.intersection (e i.castSucc) (e i.castSucc)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [contractMinusOne_multiplicity, hlocal]
    rw [hc, contraction_sum_split T e, hminus.genus_eq_zero, hminus.diag_eq_neg_weight, hsum]
    ring
  omega

end NumericalType

end
