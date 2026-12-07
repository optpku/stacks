module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Compact positive averages of rank-one operators

The representation is supplied as a parameter; no regular representation or separation
result is used. In fact commutativity of the group is unnecessary. The measure may be any
left invariant probability measure (in particular normalized Haar measure).
-/

@[expose] public section

open MeasureTheory InnerProductSpace

namespace ReasLib.CompactAveraging

variable {G E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The orbit rank-one operator, in the operator norm topology. -/
noncomputable def orbitRankOne (U : G →* E ≃ₗᵢ[ℂ] E) (v : E) (g : G) : E →L[ℂ] E :=
  rankOne ℂ (U g v) (U g v)

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace E] in
/-- Strong continuity suffices for operator norm continuity of this rank-one orbit. -/
theorem continuous_orbitRankOne (U : G →* E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x, Continuous (fun g => U g x)) (v : E) :
    Continuous (orbitRankOne U v) := by
  change Continuous (fun g => (ContinuousLinearMap.smulRightL ℂ E E)
    (innerSL ℂ (U g v)) (U g v))
  exact (ContinuousLinearMap.smulRightL ℂ E E).continuous₂.comp₂
    ((innerSL ℂ).continuous.comp (hU v)) (hU v)

variable (μ : Measure G) [IsProbabilityMeasure μ]

omit [CompleteSpace E] in
theorem integrable_orbitRankOne (U : G →* E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x, Continuous (fun g => U g x)) (v : E) :
    Integrable (orbitRankOne U v) μ :=
  (continuous_orbitRankOne U hU v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The actual Bochner integral in the Banach space of bounded operators. -/
noncomputable def average (U : G →* E ≃ₗᵢ[ℂ] E) (v : E) : E →L[ℂ] E :=
  ∫ g, orbitRankOne U v g ∂μ

theorem average_apply (U : G →* E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x, Continuous (fun g => U g x)) (v x : E) :
    average μ U v x = ∫ g, (inner ℂ (U g v) x) • U g v ∂μ := by
  exact ContinuousLinearMap.integral_apply (integrable_orbitRankOne μ U hU v) x

theorem isCompactOperator_average (U : G →* E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x, Continuous (fun g => U g x)) (v : E) :
    IsCompactOperator (average μ U v) := by
  let S := (compactOperator (RingHom.id ℂ) E E).restrictScalars ℝ
  apply S.convex.integral_mem isClosed_setOf_isCompactOperator _
    (integrable_orbitRankOne μ U hU v)
  filter_upwards [] with g
  change IsCompactOperator (rankOne ℂ (U g v) (U g v))
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_rng
    (ContinuousLinearMap.toSpanSingleton ℂ (U g v))).comp_clm (innerSL ℂ (U g v))

/-- The quadratic form is the integral of the squared absolute matrix coefficient. -/
theorem inner_average (U : G →* E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x, Continuous (fun g => U g x)) (v x : E) :
    inner ℂ x (average μ U v x) = (∫ g, ‖inner ℂ (U g v) x‖ ^ 2 ∂μ : ℝ) := by
  rw [average_apply μ U hU v, ← integral_inner]
  · rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [] with g
    simp only [inner_smul_right]
    rw [← inner_conj_symm x (U g v)]
    simpa only [Complex.ofReal_pow] using Complex.mul_conj' (inner ℂ (U g v) x)
  · exact ((hU v).inner continuous_const |>.smul (hU v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem isPositive_average (U : G →* E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x, Continuous (fun g => U g x)) (v : E) :
    (average μ U v).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hx : inner ℂ (average μ U v x) x =
      (∫ g, ‖inner ℂ (U g v) x‖ ^ 2 ∂μ : ℝ) := by
    rw [← inner_conj_symm, inner_average μ U hU v x]
    simp
  rw [hx]
  exact ⟨rfl, integral_nonneg (fun _ => sq_nonneg _)⟩

theorem isSelfAdjoint_average (U : G →* E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x, Continuous (fun g => U g x)) (v : E) :
    IsSelfAdjoint (average μ U v) :=
  (isPositive_average μ U hU v).isSelfAdjoint

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- Left invariance of the measure makes the average commute with the representation. -/
theorem average_commutes_apply (U : G →* E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x, Continuous (fun g => U g x)) (v x : E) (h : G) :
    average μ U v (U h x) = U h (average μ U v x) := by
  rw [average_apply μ U hU, average_apply μ U hU]
  calc
    (∫ g, inner ℂ (U g v) (U h x) • U g v ∂μ) =
        ∫ g, inner ℂ (U (h * g) v) (U h x) • U (h * g) v ∂μ :=
      (integral_mul_left_eq_self (μ := μ)
        (fun g => inner ℂ (U g v) (U h x) • U g v) h).symm
    _ = ∫ g, U h (inner ℂ (U g v) x • U g v) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with g
      simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        LinearIsometryEquiv.inner_map_map, map_smul]
    _ = U h (∫ g, inner ℂ (U g v) x • U g v ∂μ) :=
      (U h).toContinuousLinearEquiv.integral_comp_comm _

theorem average_commutes (U : G →* E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x, Continuous (fun g => U g x)) (v : E) (h : G) :
    (average μ U v).comp (U h).toContinuousLinearEquiv.toContinuousLinearMap =
      (U h).toContinuousLinearEquiv.toContinuousLinearMap.comp (average μ U v) := by
  ext x
  exact average_commutes_apply μ U hU v x h

end ReasLib.CompactAveraging
