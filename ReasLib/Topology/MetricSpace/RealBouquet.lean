module

public import Mathlib.Analysis.Normed.Lp.Finsupp
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Sets.OpenCover
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bouquets of real lines

`Metric.RealBouquet ι` is the union of the coordinate axes in the `L¹` direct sum
`WithLp 1 (ι →₀ ℝ)`.  Thus all axes have one common origin, while the metric restricts to the
ordinary metric on every axis.  Metric balls at the origin give the uniform neighbourhoods across
all branches.
-/

@[expose] public section

open Filter TopologicalSpace
open scoped NNReal

noncomputable section

universe u

namespace Metric

/-- The closed exponent fact used by the canonical `L¹` metric. -/
instance instFactOneLeOneNNReal : Fact ((1 : ℝ≥0) ≤ 1) :=
  ⟨le_rfl⟩

/-- The bouquet of real lines indexed by `ι`, realized as the vectors supported on at most one
coordinate in the `L¹` direct sum. -/
@[stacks 01BL "bouquet of real lines"]
def RealBouquet (ι : Type u) :=
  {x : WithLp (1 : ℝ≥0) (ι →₀ ℝ) //
    Finset.card ((WithLp.ofLp x : ι →₀ ℝ).support) ≤ 1}

namespace RealBouquet

variable {ι : Type u}

/-- The metric inherited from the ambient `L¹` direct sum. -/
noncomputable instance instMetricSpace : MetricSpace (RealBouquet ι) :=
  Subtype.metricSpace

/-- The zero vector belongs to the union of the coordinate axes. -/
theorem origin_mem :
    Finset.card ((WithLp.ofLp (0 : WithLp (1 : ℝ≥0) (ι →₀ ℝ)) : ι →₀ ℝ).support) ≤ 1 :=
  by simp

/-- The common origin of all branches of a real bouquet. -/
@[stacks 01BL "common origin"]
noncomputable def origin : RealBouquet ι :=
  ⟨0, origin_mem⟩

/-- A vector supported on one coordinate belongs to the real bouquet. -/
theorem branch_mem (i : ι) (x : ℝ) :
    Finset.card ((WithLp.ofLp (WithLp.toLp (1 : ℝ≥0) (Finsupp.single i x)) :
      ι →₀ ℝ).support) ≤ 1 := by
  rw [WithLp.ofLp_toLp]
  exact (Finset.card_le_card Finsupp.support_single_subset).trans_eq
    (Finset.card_singleton i)

/-- The canonical parametrization of the branch indexed by `i`. -/
@[stacks 01BL "branch parametrization"]
noncomputable def branch (i : ι) (x : ℝ) : RealBouquet ι :=
  ⟨WithLp.toLp (1 : ℝ≥0) (Finsupp.single i x), branch_mem i x⟩

/-- The `i`th coordinate of a point in a real bouquet. -/
def coordinate (i : ι) (x : RealBouquet ι) : ℝ :=
  x.1.ofLp i

private theorem dist_eq_sum (x y : RealBouquet ι) {s : Finset ι}
    (hx : x.1.ofLp.support ⊆ s) (hy : y.1.ofLp.support ⊆ s) :
    dist x y = ∑ i ∈ s, dist (coordinate i x) (coordinate i y) := by
  classical
  change dist x.1 y.1 = _
  simp only [Finsupp.dist_def, inv_one, NNReal.coe_one, Real.rpow_one]
  rw [Finsupp.sum_of_support_subset _
    (Finsupp.support_zipWith.trans (Finset.union_subset hx hy)) _ (by intros; rfl)]
  rfl

/-- Coordinate projection does not increase the distance in the bouquet. -/
theorem dist_coordinate_le (i : ι) (x y : RealBouquet ι) :
    dist (coordinate i x) (coordinate i y) ≤ dist x y := by
  classical
  let s := insert i (x.1.ofLp.support ∪ y.1.ofLp.support)
  rw [dist_eq_sum x y (s := s)
    (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    (Finset.subset_union_right.trans (Finset.subset_insert _ _))]
  exact Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_insert_self i _)

/-- Every coordinate function on a real bouquet is continuous. -/
theorem continuous_coordinate (i : ι) : Continuous (coordinate i) := by
  have h : LipschitzWith 1 (coordinate (ι := ι) i) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa using dist_coordinate_le i x y
  exact h.continuous

/-- The `i`th coordinate bundled as a continuous map. -/
noncomputable def coordinateMap (i : ι) : C(RealBouquet ι, ℝ) :=
  ⟨coordinate i, continuous_coordinate i⟩

/-- The signed coordinate on the unique branch containing a point, with value zero at the common
origin. -/
def axisValue (x : RealBouquet ι) : ℝ :=
  x.1.ofLp.sum fun _ r ↦ r

/-- The signed axis value is continuous. -/
theorem continuous_axisValue : Continuous (axisValue : RealBouquet ι → ℝ) := by
  classical
  have h : LipschitzWith 1 (axisValue : RealBouquet ι → ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul]
    let s := x.1.ofLp.support ∪ y.1.ofLp.support
    have hx : axisValue x = ∑ i ∈ s, coordinate i x :=
      Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (by intros; rfl)
    have hy : axisValue y = ∑ i ∈ s, coordinate i y :=
      Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (by intros; rfl)
    rw [Real.dist_eq, hx, hy, ← Finset.sum_sub_distrib,
      dist_eq_sum x y Finset.subset_union_left Finset.subset_union_right]
    simpa only [Real.dist_eq] using
      (Finset.abs_sum_le_sum_abs (fun i => coordinate i x - coordinate i y) s)
  exact h.continuous

/-- The signed axis value bundled as a continuous map. -/
noncomputable def axisValueMap : C(RealBouquet ι, ℝ) :=
  ⟨axisValue, continuous_axisValue⟩

/-- A continuous real function transported identically to every branch. -/
noncomputable def onEachBranch (f : C(ℝ, ℝ)) : C(RealBouquet ι, ℝ) :=
  f.comp axisValueMap

/-- A continuous function supported on one branch.  Subtracting `f 0` makes it vanish on all
other branches without requiring a side condition on `f`. -/
noncomputable def supportedOn (i : ι) (f : C(ℝ, ℝ)) : C(RealBouquet ι, ℝ) :=
  f.comp (coordinateMap i) - ContinuousMap.const _ (f 0)

/-- Every branch sends zero to the common origin. -/
@[simp]
theorem branch_zero (i : ι) : branch i 0 = origin := by
  apply Subtype.ext
  simp [branch, origin]

/-- Two branch parameters determine the same bouquet point exactly when their real coordinates
agree and either that common coordinate is zero or the branch indices agree. -/
@[stacks 01BL "branch identification"]
theorem branch_eq_branch_iff (i j : ι) (x y : ℝ) :
    branch i x = branch j y ↔ x = y ∧ (x = 0 ∨ i = j) := by
  constructor
  · intro h
    by_cases hij : i = j
    · subst j
      simpa [coordinate, branch] using congrArg (fun z : RealBouquet ι => coordinate i z) h
    · have hxi : x = 0 := by
        have hx := congrArg (fun z : RealBouquet ι => coordinate i z) h
        simpa [coordinate, branch, hij] using hx
      have hyj : y = 0 := by
        have hy := congrArg (fun z : RealBouquet ι => coordinate j z) h
        have hy' : (0 : ℝ) = y := by
          simpa [coordinate, branch, hij, Ne.symm hij] using hy
        exact hy'.symm
      exact ⟨hxi.trans hyj.symm, Or.inl hxi⟩
  · rintro ⟨rfl, hx | rfl⟩
    · simpa [hx] using branch_zero i
    · rfl

/-- A coordinate evaluates to the branch parameter on its own branch. -/
@[simp]
theorem coordinate_branch_same (i : ι) (x : ℝ) :
    coordinate i (branch i x) = x := by
  simp [coordinate, branch]

/-- A coordinate vanishes on every different branch. -/
theorem coordinate_branch_ne {i j : ι} (h : i ≠ j) (x : ℝ) :
    coordinate i (branch j x) = 0 := by
  simp [coordinate, branch, h]

/-- The signed axis value restricts to the identity on every branch. -/
@[simp]
theorem axisValue_branch (i : ι) (x : ℝ) : axisValue (branch i x) = x := by
  simp [axisValue, branch]

/-- A branch-supported function has the expected value on its supporting branch. -/
theorem supportedOn_branch_same (i : ι) (f : C(ℝ, ℝ)) (x : ℝ) :
    supportedOn i f (branch i x) = f x - f 0 := by
  change f (coordinate i (branch i x)) - f 0 = _
  rw [coordinate_branch_same]

/-- When `f` vanishes at zero, its branch-supported extension agrees with `f` on the supporting
branch without a normalization term. -/
@[stacks 01BL "normalized branch-supported function"]
theorem supportedOn_branch_same_of_zero (i : ι) (f : C(ℝ, ℝ))
    (hf : f 0 = 0) (x : ℝ) :
    supportedOn i f (branch i x) = f x := by
  rw [supportedOn_branch_same]
  simp [hf]

/-- A branch-supported function vanishes on every different branch. -/
theorem supportedOn_branch_ne {i j : ι} (h : i ≠ j) (f : C(ℝ, ℝ)) (x : ℝ) :
    supportedOn i f (branch j x) = 0 := by
  change f (coordinate i (branch j x)) - f 0 = 0
  rw [coordinate_branch_ne h]
  simp

/-- The distance of a branch point from the common origin is its absolute parameter. -/
theorem dist_branch_origin (i : ι) (x : ℝ) : dist (branch i x) origin = |x| := by
  classical
  rw [dist_eq_sum (branch i x) origin (s := {i})
    (by exact Finsupp.support_single_subset) (by simp [origin])]
  simp [coordinate, branch, origin]

/-- The uniform open ball of radius `r` about the common origin. -/
def uniformBall (r : ℝ) : Opens (RealBouquet ι) :=
  ⟨Metric.ball origin r, Metric.isOpen_ball⟩

/-- The standard uniform neighbourhood with radius `(n + 1)⁻¹`. -/
@[stacks 01BL "uniform neighbourhood"]
def standardNeighborhood (n : ℕ) : Opens (RealBouquet ι) :=
  uniformBall (((n + 1 : ℕ) : ℝ)⁻¹)

/-- The standard uniform neighbourhoods form a neighbourhood basis at the common origin. -/
@[stacks 01BL "uniform neighbourhood basis"]
theorem nhds_origin_hasBasis :
    (nhds (origin : RealBouquet ι)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ (standardNeighborhood (ι := ι) n : Set (RealBouquet ι))) := by
  simpa [standardNeighborhood, uniformBall, Nat.cast_add, Nat.cast_one, one_div]
    using (Metric.nhds_basis_ball_inv_nat_succ (x := (origin : RealBouquet ι)))

/-- When there are infinitely many branches, no set belonging to the neighbourhood filter of the
common origin is compact. -/
@[stacks 01BL "origin has no compact neighbourhood"]
theorem not_isCompact_of_mem_nhds_origin [Infinite ι] {K : Set (RealBouquet ι)}
    (hK : K ∈ nhds origin) : ¬ IsCompact K := by
  intro hcompact
  obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.mp hK
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  have hsep : Pairwise fun i j : ι => ε / 2 ≤ dist (branch i (ε / 2)) (branch j (ε / 2)) := by
    intro i j hij
    have h := dist_coordinate_le i (branch i (ε / 2)) (branch j (ε / 2))
    simpa only [coordinate_branch_same, coordinate_branch_ne hij, Real.dist_eq, sub_zero,
      abs_of_pos (half_pos hε)] using h
  have hemb := Metric.isClosedEmbedding_of_pairwise_le_dist (half_pos hε) hsep
  have hfinite := (hemb.isCompact_preimage hcompact).finite_of_discrete
  apply Set.infinite_univ (α := ι)
  apply hfinite.subset
  intro i _
  apply hεK
  change dist (branch i (ε / 2)) origin < ε
  rw [dist_branch_origin, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

/-- A real bouquet with infinitely many branches admits no locally compact space structure
compatible with its canonical metric topology. -/
@[stacks 01BL "not locally compact"]
theorem not_locallyCompactSpace [Infinite ι] :
    ¬ LocallyCompactSpace (RealBouquet ι) := by
  intro h
  letI := h
  obtain ⟨K, hK, hKnhds⟩ := exists_compact_mem_nhds (origin : RealBouquet ι)
  exact not_isCompact_of_mem_nhds_origin hKnhds hK

/-- Membership in a standard neighbourhood is the same interval condition on every branch. -/
theorem branch_mem_standardNeighborhood_iff (i : ι) (x : ℝ) (n : ℕ) :
    branch i x ∈ standardNeighborhood n ↔ |x| < (((n + 1 : ℕ) : ℝ)⁻¹) := by
  change dist (branch i x) origin < _ ↔ _
  rw [dist_branch_origin]

/-- The punctured part of one branch, described by its nonzero coordinate. -/
def branchAway (i : ι) : Set (RealBouquet ι) :=
  {x | coordinate i x ≠ 0}

/-- The punctured part of a branch is open. -/
theorem isOpen_branchAway (i : ι) : IsOpen (branchAway i) := by
  rw [show branchAway i = coordinate i ⁻¹' ({0}ᶜ) by rfl]
  exact isOpen_compl_singleton.preimage (continuous_coordinate i)

/-- The punctured part of one branch as an open subspace. -/
def branchOpen (i : ι) : Opens (RealBouquet ι) :=
  ⟨branchAway i, isOpen_branchAway i⟩

/-- The cover consisting of one uniform neighbourhood and all punctured branches. -/
def standardCover (n : ℕ) : Option ι → Opens (RealBouquet ι)
  | none => standardNeighborhood n
  | some i => branchOpen i

/-- A uniform neighbourhood together with all punctured branches covers the real bouquet. -/
theorem standardCover_isOpenCover (n : ℕ) : IsOpenCover (standardCover (ι := ι) n) := by
  classical
  refine IsOpenCover.of_sets (v := fun o => (standardCover (ι := ι) n o : Set (RealBouquet ι)))
    (fun o => (standardCover (ι := ι) n o).2) ?_
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hx : x ∈ standardNeighborhood n
  · exact ⟨none, hx⟩
  · have hxo : x ≠ origin := by
      intro h
      apply hx
      subst x
      change dist (origin : RealBouquet ι) origin < (((n + 1 : ℕ) : ℝ)⁻¹)
      rw [dist_self]
      positivity
    have hzero : x.1.ofLp ≠ 0 := by
      intro hz
      apply hxo
      apply Subtype.ext
      exact (WithLp.ext_iff (p := (1 : ℝ≥0))).2 hz
    obtain ⟨i, hi⟩ := (Finsupp.support_nonempty_iff.mpr hzero)
    refine ⟨some i, ?_⟩
    change coordinate i x ≠ 0
    simpa [coordinate] using (Finsupp.mem_support_iff.mp hi)

end RealBouquet

end Metric
