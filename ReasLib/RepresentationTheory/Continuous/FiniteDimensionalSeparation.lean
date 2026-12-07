module

public import ReasLib.RepresentationTheory.Continuous.CompactAveraging
public import ReasLib.RepresentationTheory.Continuous.CompactRegular.L2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.UrysohnsLemma

/-!
# Finite-dimensional invariant subspaces of compact unitary representations

Nonzero eigenspaces of the rank-one averages are finite-dimensional invariant
subspaces. The compact self-adjoint spectral theorem and full support of Haar
measure show that their common orthogonal complement is zero. In particular,
finite-dimensional subrepresentations detect every nonidentity translation.

The Hilbert space here has its inner-product norm throughout. No separation by
characters, metrizability, or biduality theorem is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace ReasLib.FiniteDimensionalSeparation

variable {G E : Type*} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Invariance under every operator of the given representation. -/
def IsInvariant (U : G →* E ≃ₗᵢ[ℂ] E) (W : Submodule ℂ E) : Prop :=
  ∀ g x, x ∈ W → U g x ∈ W

/-- The supremum, equivalently the linear span, of all finite-dimensional
invariant subspaces. This definition makes no choice of subspaces or bases. -/
def finiteInvariantSpan (U : G →* E ≃ₗᵢ[ℂ] E) : Submodule ℂ E :=
  ⨆ W : {W : Submodule ℂ E // FiniteDimensional ℂ W ∧ IsInvariant U W}, W.val

theorem le_finiteInvariantSpan (U : G →* E ≃ₗᵢ[ℂ] E) (W : Submodule ℂ E)
    (hW : FiniteDimensional ℂ W) (hInv : IsInvariant U W) :
    W ≤ finiteInvariantSpan U :=
  le_iSup_of_le ⟨W, hW, hInv⟩ le_rfl

/-- Restriction is explicit: its inverse is the action of the inverse group element. -/
def restrict (U : G →* E ≃ₗᵢ[ℂ] E) (W : Submodule ℂ E) (hW : IsInvariant U W) :
    G →* W ≃ₗᵢ[ℂ] W where
  toFun g :=
    { toFun := fun x => ⟨U g x, hW g x x.property⟩
      invFun := fun x => ⟨U g⁻¹ x, hW g⁻¹ x x.property⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (map_add (U g) (x : E) (y : E))
      map_smul' := fun c x => Subtype.ext (map_smul (U g) c (x : E))
      norm_map' := fun x => (U g).norm_map x }
  map_one' := by
    ext x
    exact congrArg (fun e : E ≃ₗᵢ[ℂ] E => e (x : E)) U.map_one
  map_mul' g h := by
    ext x
    exact congrArg (fun e : E ≃ₗᵢ[ℂ] E => e (x : E)) (U.map_mul g h)

@[simp] theorem restrict_apply (U : G →* E ≃ₗᵢ[ℂ] E) (W : Submodule ℂ E)
    (hW : IsInvariant U W) (g : G) (x : W) :
    (restrict U W hW g x : E) = U g x := rfl

/-- Strong continuity passes to every invariant subspace with its induced topology. -/
theorem stronglyContinuous_restrict [TopologicalSpace G] (U : G →* E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x, Continuous (fun g => U g x))
    (W : Submodule ℂ E) (hW : IsInvariant U W) (x : W) :
    Continuous (fun g => restrict U W hW g x) :=
  (hU x).subtype_mk _

section Spectral

variable [CompleteSpace E]

/-- The spectral theorem also identifies the common orthogonal complement of
the nonzero eigenspaces with vectors annihilated by the operator. -/
theorem apply_eq_zero_of_orthogonal_nonzero_eigenspaces (T : E →L[ℂ] E)
    (hT : IsCompactOperator T) (hSym : T.IsSymmetric) (x : E)
    (hx : ∀ a : ℂ, a ≠ 0 → x ∈ (Module.End.eigenspace T.toLinearMap a)ᗮ) :
    T x = 0 := by
  have hTx : T x ∈ (⨆ a : ℂ, Module.End.eigenspace T.toLinearMap a)ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    refine (Submodule.mem_iInf _).mpr ?_
    intro a y hy
    have hTy := Module.End.mem_eigenspace_iff.mp hy
    change T y = a • y at hTy
    have hs : inner ℂ (T y) x = inner ℂ y (T x) := hSym y x
    rw [← hs, hTy, inner_smul_left]
    by_cases ha : a = 0
    · simp [ha]
    · rw [hx a ha y hy, mul_zero]
  rw [T.orthogonalComplement_iSup_eigenspaces_eq_bot hT hSym] at hTx
  exact hTx

end Spectral

section Averaging

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
  [CompleteSpace E] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  (U : G →* E ≃ₗᵢ[ℂ] E)

omit [MeasurableMul G] [μ.IsMulLeftInvariant] in
theorem finiteDimensional_average_eigenspace
    (hU : ∀ x, Continuous (fun g => U g x)) (v : E) (a : ℂ) (ha : a ≠ 0) :
    FiniteDimensional ℂ (Module.End.eigenspace
      (CompactAveraging.average μ U v).toLinearMap a) :=
  (CompactAveraging.average μ U v).finite_dimensional_eigenspace
    (CompactAveraging.isCompactOperator_average μ U hU v) a ha

theorem isInvariant_average_eigenspace
    (hU : ∀ x, Continuous (fun g => U g x)) (v : E) (a : ℂ) :
    IsInvariant U (Module.End.eigenspace (CompactAveraging.average μ U v).toLinearMap a) := by
  intro g x hx
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  change CompactAveraging.average μ U v x = a • x at hx
  change CompactAveraging.average μ U v (U g x) = a • U g x
  rw [CompactAveraging.average_commutes_apply μ U hU, hx, map_smul]

theorem average_eigenspace_le_finiteInvariantSpan
    (hU : ∀ x, Continuous (fun g => U g x)) (v : E) (a : ℂ) (ha : a ≠ 0) :
    Module.End.eigenspace (CompactAveraging.average μ U v).toLinearMap a ≤
      finiteInvariantSpan U :=
  le_finiteInvariantSpan U _ (finiteDimensional_average_eigenspace μ U hU v a ha)
    (isInvariant_average_eigenspace μ U hU v a)

theorem average_eq_zero_of_mem_orthogonal
    (hU : ∀ x, Continuous (fun g => U g x)) (v x : E)
    (hx : x ∈ (finiteInvariantSpan U)ᗮ) : CompactAveraging.average μ U v x = 0 := by
  apply apply_eq_zero_of_orthogonal_nonzero_eigenspaces _
    (CompactAveraging.isCompactOperator_average μ U hU v)
    (CompactAveraging.isSelfAdjoint_average μ U hU v).isSymmetric x
  intro a ha
  exact Submodule.orthogonal_le (average_eigenspace_le_finiteInvariantSpan μ U hU v a ha) hx

end Averaging

section Density

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableMul G] [CompleteSpace E]

/-- Full support is used here: a continuous nonnegative coefficient with zero
integral vanishes at the identity, where its value detects the vector itself. -/
theorem eq_zero_of_mem_orthogonal (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (U : G →* E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x, Continuous (fun g => U g x)) (x : E) (hx : x ∈ (finiteInvariantSpan U)ᗮ) : x = 0 := by
  have hcont : Continuous (fun g => ‖inner ℂ (U g x) x‖ ^ 2) :=
    ((hU x).inner continuous_const).norm.pow 2
  have hint := hcont.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hz : (∫ g, ‖inner ℂ (U g x) x‖ ^ 2 ∂μ) = 0 := by
    apply Complex.ofReal_injective
    rw [← CompactAveraging.inner_average μ U hU x x,
      average_eq_zero_of_mem_orthogonal μ U hU x x hx, inner_zero_right]
    rfl
  have hae := (integral_eq_zero_iff_of_nonneg (fun g => sq_nonneg _) hint).mp hz
  have heq := MeasureTheory.Measure.eq_of_ae_eq hae hcont continuous_const
  have hone := congrFun heq 1
  simpa using hone

theorem orthogonal_finiteInvariantSpan_eq_bot (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (U : G →* E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x, Continuous (fun g => U g x)) : (finiteInvariantSpan U)ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  exact eq_zero_of_mem_orthogonal μ U hU x hx

/-- Finite-dimensional invariant subspaces linearly span a dense subspace. -/
theorem topologicalClosure_finiteInvariantSpan (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (U : G →* E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x, Continuous (fun g => U g x)) :
    (finiteInvariantSpan U).topologicalClosure = ⊤ :=
  (finiteInvariantSpan U).topologicalClosure_eq_top_iff.mpr
    (orthogonal_finiteInvariantSpan_eq_bot μ U hU)

/-- Any nonfixed vector is detected on a finite-dimensional invariant subspace. -/
theorem exists_finiteDimensional_invariant_ne (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (U : G →* E ≃ₗᵢ[ℂ] E)
    (hU : ∀ x, Continuous (fun g => U g x)) (g : G)
    (hg : ∃ x : E, U g x ≠ x) :
    ∃ W : Submodule ℂ E, FiniteDimensional ℂ W ∧ IsInvariant U W ∧
      ∃ x : W, U g x ≠ (x : E) := by
  by_contra! h
  let K := ((U g).toContinuousLinearEquiv.toContinuousLinearMap -
    ContinuousLinearMap.id ℂ E).ker
  have hle : finiteInvariantSpan U ≤ K := by
    apply iSup_le
    intro W x hx
    change U g x - x = 0
    exact sub_eq_zero.mpr (h W.val W.property.1 W.property.2 ⟨x, hx⟩)
  have htop : (⊤ : Submodule ℂ E) ≤ K := by
    rw [← topologicalClosure_finiteInvariantSpan μ U hU]
    exact Submodule.topologicalClosure_minimal _ hle
      (ContinuousLinearMap.isClosed_ker _)
  obtain ⟨x, hx⟩ := hg
  exact hx (sub_eq_zero.mp (htop (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ E))))

end Density

section Regular

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- Haar full support makes every nonidentity left translation nontrivial on L². -/
theorem regularL2_exists_nonfixed {g : G} (hg : g ≠ 1) :
    ∃ x : Lp ℂ 2 μ, CompactRegular.regularL2Hom μ g x ≠ x := by
  have hinv : g⁻¹ ≠ 1 := inv_ne_one.mpr hg
  obtain ⟨f, h1, hg', _⟩ := exists_continuous_zero_one_of_isClosed
    (s := ({1} : Set G)) (t := {g⁻¹}) isClosed_singleton isClosed_singleton
    (Set.disjoint_singleton.mpr hinv.symm)
  let F : C(G, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  let x := ContinuousMap.toLp 2 μ ℂ F
  refine ⟨x, fun hx => ?_⟩
  have hto := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ F
  have hcomp := (measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving.ae_eq hto
  have hreg := CompactRegular.regularL2_ae μ g x
  change CompactRegular.regularL2 μ g x = x at hx
  rw [hx] at hreg
  have hae : (fun y => F (g⁻¹ * y)) =ᵐ[μ] F :=
    hcomp.symm.trans (hreg.symm.trans hto)
  have heq := MeasureTheory.Measure.eq_of_ae_eq hae
    (F.continuous.comp (continuous_const.mul continuous_id)) F.continuous
  have hone := congrFun heq 1
  have hf1 : f 1 = 0 := h1 (Set.mem_singleton _)
  have hfg : f g⁻¹ = 1 := hg' (Set.mem_singleton _)
  simpa [F, hf1, hfg] using hone

/-- Every nonidentity group element acts nontrivially on a finite-dimensional
invariant subspace of the regular representation. Its restricted action is strongly
continuous by `stronglyContinuous_restrict`. -/
theorem regularL2_finiteDimensional_separation [IsProbabilityMeasure μ]
    {g : G} (hg : g ≠ 1) :
    ∃ W : Submodule ℂ (Lp ℂ 2 μ), FiniteDimensional ℂ W ∧
      ∃ hW : IsInvariant (CompactRegular.regularL2Hom μ) W,
        restrict (CompactRegular.regularL2Hom μ) W hW g ≠ 1 := by
  obtain ⟨W, hfin, hInv, x, hx⟩ := exists_finiteDimensional_invariant_ne μ
    (CompactRegular.regularL2Hom μ) (CompactRegular.stronglyContinuous_regularL2 μ)
    g (regularL2_exists_nonfixed μ hg)
  refine ⟨W, hfin, hInv, fun heq => hx ?_⟩
  exact congrArg (fun e : W ≃ₗᵢ[ℂ] W => (e x : Lp ℂ 2 μ)) heq

end Regular

end ReasLib.FiniteDimensionalSeparation
