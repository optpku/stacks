module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import ReasLib.AlgebraicGeometry.NumericalType
public import ReasLib.AlgebraicGeometry.NumericalType.MinusTwoIndex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace NumericalType

/-- The simple graph whose edges are the positive off-diagonal intersections of a numerical type. -/
public def intersectionGraph (T : NumericalType) : SimpleGraph (Fin T.n) :=
  SimpleGraph.fromRel fun i j ↦ 0 < T.intersection i j

/-- Two indices are adjacent in `intersectionGraph` exactly when they are distinct and their intersection is positive. -/
public theorem intersectionGraph_adj (T : NumericalType) (i j : Fin T.n) :
    T.intersectionGraph.Adj i j ↔ i ≠ j ∧ 0 < T.intersection i j := by
  rw [intersectionGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hij, hij' | hji'⟩
    · exact ⟨hij, hij'⟩
    · exact ⟨hij, by simpa [T.symmetric i j] using hji'⟩
  · rintro ⟨hij, hij'⟩
    exact ⟨hij, Or.inl hij'⟩

/-- The positive-intersection graph of a numerical type is connected. -/
public theorem intersectionGraph_connected (T : NumericalType) :
    T.intersectionGraph.Connected := by
  letI : Nonempty (Fin T.n) := ⟨⟨0, T.n_pos⟩⟩
  have hpre : T.intersectionGraph.Preconnected := by
    intro i j
    by_contra hnot
    let I : Set (Fin T.n) := {x | T.intersectionGraph.Reachable i x}
    have hI : I.Nonempty := ⟨i, SimpleGraph.Reachable.refl i⟩
    have hIproper : I ≠ Set.univ := by
      intro hIu
      apply hnot
      have hj : j ∈ I := by rw [hIu]; trivial
      exact hj
    obtain ⟨x, hx, y, hy, hxy⟩ := T.connected I hI hIproper
    have hxy_ne : x ≠ y := by
      intro hxy_eq
      subst y
      exact hy hx
    have hxy_nonneg := T.offDiagonal_nonnegative x y hxy_ne
    have hxy_pos : 0 < T.intersection x y :=
      lt_of_le_of_ne hxy_nonneg (Ne.symm hxy)
    have hadj : T.intersectionGraph.Adj x y :=
      (intersectionGraph_adj T x y).2 ⟨hxy_ne, hxy_pos⟩
    exact hy (show T.intersectionGraph.Reachable i y from hx.trans hadj.reachable)
  exact ⟨hpre⟩

/-- The number of pairs `i < j` with positive intersection in a numerical type. -/
public def edgeCount (T : NumericalType) : ℕ :=
  ((Finset.univ : Finset (Fin T.n × Fin T.n)).filter fun ij ↦
    ij.1 < ij.2 ∧ 0 < T.intersection ij.1 ij.2).card

/-- `edgeCount` is the cardinality of the filtered set of pairs `i < j` with positive intersection. -/
public theorem edgeCount_eq_card_filter (T : NumericalType) :
    T.edgeCount =
      ((Finset.univ : Finset (Fin T.n × Fin T.n)).filter fun ij ↦
        ij.1 < ij.2 ∧ 0 < T.intersection ij.1 ij.2).card := rfl

/-- `edgeCount` is the cardinality of the edge set of `intersectionGraph`. -/
public theorem edgeCount_eq_card_edgeSet (T : NumericalType) :
    T.edgeCount = Nat.card T.intersectionGraph.edgeSet := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  unfold edgeCount
  apply Finset.card_bij (fun ij _ ↦ s(ij.1, ij.2))
  · intro ij hij
    have h := (Finset.mem_filter.mp hij).2
    exact SimpleGraph.mem_edgeFinset.mpr
      ((SimpleGraph.mem_edgeSet T.intersectionGraph).mpr ((intersectionGraph_adj T _ _).mpr
        ⟨ne_of_lt h.1, h.2⟩))
  · intro ij hij kl hkl heq
    have hij' := (Finset.mem_filter.mp hij).2.1
    have hkl' := (Finset.mem_filter.mp hkl).2.1
    rcases Sym2.eq_iff.mp heq with h | h
    · exact Prod.ext h.1 h.2
    · omega
  · intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      have h := (intersectionGraph_adj T i j).mp
        ((SimpleGraph.mem_edgeSet T.intersectionGraph).mp (SimpleGraph.mem_edgeFinset.mp he))
      rcases lt_or_gt_of_ne h.1 with hij | hji
      · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, h.2⟩, rfl⟩
      · refine ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, ?_⟩, ?_⟩
        · simpa [T.symmetric j i] using h.2
        · exact Sym2.eq_swap

/-- The number of indices of a numerical type is at most one more than its number of positive off-diagonal intersections. -/
public theorem n_le_edgeCount_add_one (T : NumericalType) :
    T.n ≤ T.edgeCount + 1 := by
  have h := (intersectionGraph_connected T).card_vert_le_card_edgeSet_add_one
  simpa [edgeCount_eq_card_edgeSet T] using h

/-- The integer expression `1 - T.n + T.edgeCount` associated to a numerical type is nonnegative. -/
public theorem topologicalGenusExpression_nonnegative (T : NumericalType) :
    0 ≤ (1 : ℤ) - T.n + T.edgeCount := by
  have h := n_le_edgeCount_add_one T
  omega

/-- A proper collection of minus-two indices cannot carry positive subharmonic
coefficients for any prescribed collection of positive intersections. -/
public theorem noMinusTwoSubgraph_of_subharmonic (T : NumericalType) {k : ℕ}
    (hk : 0 < k) (hn : k < T.n) (v : Fin k ↪ Fin T.n)
    (hminusTwo : ∀ r, IsMinusTwoIndex T.componentGenus T.weight T.intersection (v r))
    (c : Fin k → ℤ) (hc : ∀ r, 0 < c r)
    (N : Fin k → Finset (Fin k))
    (hN : ∀ r s, s ∈ N r → r ≠ s ∧ 0 < T.intersection (v r) (v s))
    (hsub : ∀ r, 2 * c r ≤ ∑ s ∈ N r, c s) : False := by
  classical
  let f : Fin T.n → ℤ := fun j ↦ ∑ s, T.intersection j (v s) * c s
  have hoff (r s : Fin k) (hrs : r ≠ s) :
      0 ≤ T.intersection (v r) (v s) * c s :=
    mul_nonneg (T.offDiagonal_nonnegative _ _ (fun h ↦ hrs (v.injective h)))
      (le_of_lt (hc s))
  have hselected (r : Fin k) : 0 ≤ f (v r) := by
    have hw : (0 : ℤ) < T.weight (v r) := Int.natCast_pos.mpr (T.weight_pos _)
    have hbound :
        (T.weight (v r) : ℤ) * (∑ s ∈ N r, c s) ≤
          ∑ s ∈ N r, T.intersection (v r) (v s) * c s := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s hs
      have hpos := (hN r s hs).2
      obtain ⟨q, hq⟩ := T.weight_dvd (v r) (v s)
      have hqpos : 0 < q := by nlinarith
      have hle : (T.weight (v r) : ℤ) ≤ T.intersection (v r) (v s) := by
        nlinarith
      exact mul_le_mul_of_nonneg_right hle (le_of_lt (hc s))
    have hsubset : N r ⊆ Finset.univ.erase r := by
      intro s hs
      exact Finset.mem_erase.mpr ⟨(hN r s hs).1.symm, Finset.mem_univ _⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun s hs _ ↦ hoff r s (Finset.mem_erase.mp hs).1.symm)
    have hdiag := (hminusTwo r).diag_eq_neg_two_mul_weight
    have heq : f (v r) =
        (∑ s ∈ Finset.univ.erase r, T.intersection (v r) (v s) * c s) +
          (-2 * (T.weight (v r) : ℤ)) * c r := by
      dsimp [f]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), hdiag]
    have hmul := mul_le_mul_of_nonneg_left (hsub r) (le_of_lt hw)
    nlinarith
  have hnonneg (j : Fin T.n) : 0 ≤ f j := by
    by_cases hj : j ∈ Set.range v
    · obtain ⟨r, rfl⟩ := hj
      exact hselected r
    · apply Finset.sum_nonneg
      intro s _
      exact mul_nonneg (T.offDiagonal_nonnegative _ _
        (fun h ↦ hj ⟨s, h.symm⟩)) (le_of_lt (hc s))
  have hzero : ∑ j, (T.multiplicity j : ℤ) * f j = 0 := by
    simp only [f, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcol (s : Fin k) :
        (∑ j, (T.multiplicity j : ℤ) * (T.intersection j (v s) * c s)) = 0 := by
      calc
        _ = (∑ j, T.intersection (v s) j * (T.multiplicity j : ℤ)) * c s := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          rw [T.symmetric j (v s)]
          ring
        _ = 0 := by rw [T.rowSum_eq_zero, zero_mul]
    simp only [hcol, Finset.sum_const_zero]
  have hproper : Set.range v ≠ Set.univ := by
    intro h
    have hsurj : Function.Surjective v := fun j ↦ by
      have hj : j ∈ Set.range v := by rw [h]; trivial
      exact hj
    have hcard := Fintype.card_le_of_surjective v hsurj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨i, ⟨r, rfl⟩, j, hj, hij⟩ :=
    T.connected (Set.range v) ⟨v ⟨0, hk⟩, ⟨⟨0, hk⟩, rfl⟩⟩ hproper
  have hne : v r ≠ j := fun h ↦ hj ⟨r, h⟩
  have hpos : 0 < T.intersection j (v r) := by
    rw [T.symmetric j (v r)]
    exact lt_of_le_of_ne (T.offDiagonal_nonnegative _ _ hne) (Ne.symm hij)
  have hterm : 0 < f j := by
    apply (Finset.sum_pos_iff_of_nonneg (fun s _ ↦
      mul_nonneg (T.offDiagonal_nonnegative _ _ (fun h ↦ hj ⟨s, h.symm⟩))
        (le_of_lt (hc s)))).mpr
    exact ⟨r, Finset.mem_univ _, mul_pos hpos (hc r)⟩
  have htotal : 0 < ∑ j, (T.multiplicity j : ℤ) * f j := by
    apply (Finset.sum_pos_iff_of_nonneg (fun j _ ↦
      mul_nonneg (Int.natCast_nonneg _) (hnonneg j))).mpr
    exact ⟨j, Finset.mem_univ _, mul_pos
      (Int.natCast_pos.mpr (T.multiplicity_pos _)) hterm⟩
  omega

/-- In a numerical type with more than five indices, five distinct `(-2)`-indices
cannot have positive intersection between one central index and each of the other four. -/
public theorem noFourMinusTwoNeighbors (T : NumericalType) (hn : 5 < T.n)
    (v : Fin 5 ↪ Fin T.n)
    (hminusTwo : ∀ r,
      IsMinusTwoIndex T.componentGenus T.weight T.intersection (v r))
    (hhi : 0 < T.intersection (v 0) (v 1))
    (hhj : 0 < T.intersection (v 0) (v 2))
    (hhk : 0 < T.intersection (v 0) (v 3))
    (hhl : 0 < T.intersection (v 0) (v 4)) : False := by
  let c : Fin 5 → ℤ := ![2, 1, 1, 1, 1]
  let N : Fin 5 → Finset (Fin 5) := ![{1, 2, 3, 4}, {0}, {0}, {0}, {0}]
  apply noMinusTwoSubgraph_of_subharmonic T (by decide) hn v hminusTwo c
    (by intro r; fin_cases r <;> norm_num [c]) N
  · intro r s hs
    have hsym (a b : Fin 5) (h : 0 < T.intersection (v a) (v b)) :
        0 < T.intersection (v b) (v a) := by simpa only [T.symmetric] using h
    fin_cases r <;> fin_cases s
    all_goals first
      | exact absurd hs (by decide)
      | exact ⟨by decide, hhi⟩
      | exact ⟨by decide, hhj⟩
      | exact ⟨by decide, hhk⟩
      | exact ⟨by decide, hhl⟩
      | exact ⟨by decide, hsym _ _ hhi⟩
      | exact ⟨by decide, hsym _ _ hhj⟩
      | exact ⟨by decide, hsym _ _ hhk⟩
      | exact ⟨by decide, hsym _ _ hhl⟩
  · intro r
    fin_cases r <;> decide

/-- In a numerical type with more than seven indices, seven distinct `(-2)`-indices
cannot form three length-two arms with nonzero intersections meeting at a common center. -/
public theorem noThreeArmedMinusTwoSubgraph (T : NumericalType) (hn : 7 < T.n)
    (v : Fin 7 ↪ Fin T.n)
    (hminusTwo : ∀ r,
      IsMinusTwoIndex T.componentGenus T.weight T.intersection (v r))
    (hfg : T.intersection (v 0) (v 1) ≠ 0)
    (hgh : T.intersection (v 1) (v 2) ≠ 0)
    (hij : T.intersection (v 3) (v 4) ≠ 0)
    (hjh : T.intersection (v 4) (v 2) ≠ 0)
    (hkl : T.intersection (v 5) (v 6) ≠ 0)
    (hlh : T.intersection (v 6) (v 2) ≠ 0) : False := by
  have hpositive (a b : Fin 7) (hab : a ≠ b)
      (h : T.intersection (v a) (v b) ≠ 0) :
      0 < T.intersection (v a) (v b) :=
    lt_of_le_of_ne (T.offDiagonal_nonnegative _ _ (fun he ↦ hab (v.injective he)))
      (Ne.symm h)
  let c : Fin 7 → ℤ := ![1, 2, 3, 1, 2, 1, 2]
  let N : Fin 7 → Finset (Fin 7) := ![{1}, {0, 2}, {1, 4, 6}, {4}, {2, 3}, {6}, {2, 5}]
  apply noMinusTwoSubgraph_of_subharmonic T (by decide) hn v hminusTwo c
    (by intro r; fin_cases r <;> norm_num [c]) N
  · intro r s hs
    have hsym (a b : Fin 7) (h : 0 < T.intersection (v a) (v b)) :
        0 < T.intersection (v b) (v a) := by simpa only [T.symmetric] using h
    fin_cases r <;> fin_cases s
    all_goals first
      | exact absurd hs (by decide)
      | exact ⟨by decide, hpositive _ _ (by decide) hfg⟩
      | exact ⟨by decide, hsym _ _ (hpositive _ _ (by decide) hfg)⟩
      | exact ⟨by decide, hpositive _ _ (by decide) hgh⟩
      | exact ⟨by decide, hsym _ _ (hpositive _ _ (by decide) hgh)⟩
      | exact ⟨by decide, hpositive _ _ (by decide) hij⟩
      | exact ⟨by decide, hsym _ _ (hpositive _ _ (by decide) hij)⟩
      | exact ⟨by decide, hpositive _ _ (by decide) hjh⟩
      | exact ⟨by decide, hsym _ _ (hpositive _ _ (by decide) hjh)⟩
      | exact ⟨by decide, hpositive _ _ (by decide) hkl⟩
      | exact ⟨by decide, hsym _ _ (hpositive _ _ (by decide) hkl)⟩
      | exact ⟨by decide, hpositive _ _ (by decide) hlh⟩
      | exact ⟨by decide, hsym _ _ (hpositive _ _ (by decide) hlh)⟩
  · intro r
    fin_cases r <;> decide

/-- In a numerical type with more than eight indices, eight distinct `(-2)`-indices
cannot form a seven-edge chain with one additional edge from the last index to
the fourth index. -/
public theorem noForkedSevenChainMinusTwoSubgraph (T : NumericalType) (hn : 8 < T.n)
    (v : Fin 8 ↪ Fin T.n)
    (hminusTwo : ∀ r,
      IsMinusTwoIndex T.componentGenus T.weight T.intersection (v r))
    (hef : T.intersection (v 0) (v 1) ≠ 0)
    (hfg : T.intersection (v 1) (v 2) ≠ 0)
    (hgh : T.intersection (v 2) (v 3) ≠ 0)
    (hhi : T.intersection (v 3) (v 4) ≠ 0)
    (hij : T.intersection (v 4) (v 5) ≠ 0)
    (hjk : T.intersection (v 5) (v 6) ≠ 0)
    (hlh : T.intersection (v 7) (v 3) ≠ 0) : False := by
  have hpositive (a b : Fin 8) (hab : a ≠ b)
      (h : T.intersection (v a) (v b) ≠ 0) :
      0 < T.intersection (v a) (v b) :=
    lt_of_le_of_ne (T.offDiagonal_nonnegative _ _ (fun he ↦ hab (v.injective he)))
      (Ne.symm h)
  let c : Fin 8 → ℤ := ![1, 2, 3, 4, 3, 2, 1, 2]
  let N : Fin 8 → Finset (Fin 8) := ![{1}, {0, 2}, {1, 3}, {2, 4, 7}, {3, 5}, {4, 6}, {5}, {3}]
  apply noMinusTwoSubgraph_of_subharmonic T (by decide) hn v hminusTwo c
    (by intro r; fin_cases r <;> norm_num [c]) N
  · intro r s hs
    have hsym (a b : Fin 8) (h : 0 < T.intersection (v a) (v b)) :
        0 < T.intersection (v b) (v a) := by simpa only [T.symmetric] using h
    fin_cases r <;> fin_cases s
    all_goals first
      | exact absurd hs (by decide)
      | exact ⟨by decide, hpositive _ _ (by decide) hef⟩
      | exact ⟨by decide, hsym _ _ (hpositive _ _ (by decide) hef)⟩
      | exact ⟨by decide, hpositive _ _ (by decide) hfg⟩
      | exact ⟨by decide, hsym _ _ (hpositive _ _ (by decide) hfg)⟩
      | exact ⟨by decide, hpositive _ _ (by decide) hgh⟩
      | exact ⟨by decide, hsym _ _ (hpositive _ _ (by decide) hgh)⟩
      | exact ⟨by decide, hpositive _ _ (by decide) hhi⟩
      | exact ⟨by decide, hsym _ _ (hpositive _ _ (by decide) hhi)⟩
      | exact ⟨by decide, hpositive _ _ (by decide) hij⟩
      | exact ⟨by decide, hsym _ _ (hpositive _ _ (by decide) hij)⟩
      | exact ⟨by decide, hpositive _ _ (by decide) hjk⟩
      | exact ⟨by decide, hsym _ _ (hpositive _ _ (by decide) hjk)⟩
      | exact ⟨by decide, hpositive _ _ (by decide) hlh⟩
      | exact ⟨by decide, hsym _ _ (hpositive _ _ (by decide) hlh)⟩
  · intro r
    fin_cases r <;> decide

/-- In a numerical type with more than nine indices, nine distinct `(-2)`-indices
cannot form a chain from positions `0` through `7` with nonzero intersections,
together with a nonzero intersection between positions `8` and `4`. -/
public theorem noForkedEightChainMinusTwoSubgraph (T : NumericalType) (hn : 9 < T.n)
    (v : Fin 9 ↪ Fin T.n)
    (hminusTwo : ∀ r,
      IsMinusTwoIndex T.componentGenus T.weight T.intersection (v r))
    (hde : T.intersection (v 0) (v 1) ≠ 0)
    (hef : T.intersection (v 1) (v 2) ≠ 0)
    (hfg : T.intersection (v 2) (v 3) ≠ 0)
    (hgh : T.intersection (v 3) (v 4) ≠ 0)
    (hhi : T.intersection (v 4) (v 5) ≠ 0)
    (hij : T.intersection (v 5) (v 6) ≠ 0)
    (hjk : T.intersection (v 6) (v 7) ≠ 0)
    (hlh : T.intersection (v 8) (v 4) ≠ 0) : False := by
  let e : Fin 8 ↪ Fin 9 :=
    ⟨fun i ↦ ⟨i.val + 1, by omega⟩, by
      intro i j h
      apply Fin.ext
      have := congrArg Fin.val h
      simpa using this⟩
  exact noForkedSevenChainMinusTwoSubgraph T (by omega) (e.trans v)
    (fun r ↦ hminusTwo (e r)) hef hfg hgh hhi hij hjk hlh

/-- For `4 ≤ t` and `t + 2 < T.n`, no `t + 2` distinct `(-2)`-indices can have
positive intersections along the chain from positions `1` through `t`, together
with positive intersections between positions `0` and `2`, and positions
`t - 1` and `t + 1`. -/
public theorem noDoubleForkMinusTwoSubgraph (T : NumericalType) (t : ℕ) (ht : 4 ≤ t)
    (hn : t + 2 < T.n) (v : Fin (t + 2) ↪ Fin T.n)
    (hminusTwo : ∀ r,
      IsMinusTwoIndex T.componentGenus T.weight T.intersection (v r))
    (hchain : ∀ r s, 1 ≤ r.val → r.val + 1 = s.val → s.val ≤ t →
      0 < T.intersection (v r) (v s))
    (hleft : ∀ r s, r.val = 0 → s.val = 2 →
      0 < T.intersection (v r) (v s))
    (hright : ∀ r s, r.val + 1 = t → s.val = t + 1 →
      0 < T.intersection (v r) (v s)) : False := by
  classical
  let c : Fin (t + 2) → ℤ := fun r ↦ if r.val ≤ 1 ∨ t ≤ r.val then 1 else 2
  let N : Fin (t + 2) → Finset (Fin (t + 2)) := fun r ↦
    if h₁ : r.val ≤ 1 then {⟨2, by omega⟩}
    else if h₂ : t ≤ r.val then {⟨t - 1, by omega⟩}
    else if h₃ : r.val = 2 then {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩}
    else if h₄ : r.val + 1 = t then
      {⟨t - 2, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩}
    else {⟨r.val - 1, by omega⟩, ⟨r.val + 1, by omega⟩}
  let R (r s : Fin (t + 2)) : Prop :=
    (1 ≤ r.val ∧ r.val + 1 = s.val ∧ s.val ≤ t) ∨
    (1 ≤ s.val ∧ s.val + 1 = r.val ∧ r.val ≤ t) ∨
    (r.val = 0 ∧ s.val = 2) ∨ (s.val = 0 ∧ r.val = 2) ∨
    (r.val + 1 = t ∧ s.val = t + 1) ∨ (s.val + 1 = t ∧ r.val = t + 1)
  have hR (r s : Fin (t + 2)) (hs : s ∈ N r) : R r s := by
    dsimp [N] at hs
    split_ifs at hs <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero, Fin.val_one] at hs <;>
      dsimp [R] <;> omega
  apply noMinusTwoSubgraph_of_subharmonic T (by omega) hn v hminusTwo c
    (by intro r; dsimp [c]; split_ifs <;> norm_num) N
  · intro r s hs
    have hrel := hR r s hs
    have hne : r ≠ s := by
      intro he
      have hval := congrArg Fin.val he
      dsimp [R] at hrel
      omega
    refine ⟨hne, ?_⟩
    have hsym (a b : Fin (t + 2)) (h : 0 < T.intersection (v a) (v b)) :
        0 < T.intersection (v b) (v a) := by simpa only [T.symmetric] using h
    rcases hrel with h | h | h | h | h | h
    · exact hchain r s h.1 h.2.1 h.2.2
    · exact hsym _ _ (hchain s r h.1 h.2.1 h.2.2)
    · exact hleft r s h.1 h.2
    · exact hsym _ _ (hleft s r h.1 h.2)
    · exact hright r s h.1 h.2
    · exact hsym _ _ (hright s r h.1 h.2)
  · intro r
    dsimp [N]
    split_ifs
    · simp only [Finset.sum_singleton, c]
      split_ifs <;> omega
    · simp only [Finset.sum_singleton, c]
      split_ifs <;> omega
    · rw [Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
            Fin.val_zero, Fin.val_one]
          omega)]
      rw [Finset.sum_insert (by
          simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_one]
          omega), Finset.sum_singleton]
      dsimp [c]
      split_ifs <;> omega
    · rw [Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega)]
      rw [Finset.sum_insert (by
          simp only [Finset.mem_singleton, Fin.ext_iff]
          omega), Finset.sum_singleton]
      dsimp [c]
      split_ifs <;> omega
    · rw [Finset.sum_insert (by
          simp only [Finset.mem_singleton, Fin.ext_iff]
          omega), Finset.sum_singleton]
      dsimp [c]
      split_ifs <;> omega

end NumericalType
