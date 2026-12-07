module

public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Separation.Profinite
public import ReasLib.RepresentationTheory.Continuous.FiniteDimensionalSeparation
public import ReasLib.RepresentationTheory.Continuous.CompactRegular.ContinuousFunctions

@[expose] public section

open Set Filter Topology

namespace FiniteExponent

/-- A compact Hausdorff totally disconnected additive group has open additive subgroups
inside every neighborhood of zero.  The conclusion is exposed as a local theorem rather
than an instance so that callers do not install a global nonarchimedean topology. -/
theorem nonarchimedean_of_compact_t2_totallyDisconnected
    (G : Type*) [AddCommGroup G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [IsTopologicalAddGroup G] [TotallyDisconnectedSpace G] :
    NonarchimedeanAddGroup G := by
  constructor
  intro U hU
  obtain ⟨W, hWU, hWopen, h0W⟩ := mem_nhds_iff.mp hU
  obtain ⟨C, hCclopen, h0C, hCW⟩ :=
    compact_exists_isClopen_in_isOpen hWopen h0W
  obtain ⟨V, hVC⟩ :=
    IsTopologicalAddGroup.exist_openAddSubgroup_sub_clopen_nhds_of_zero hCclopen h0C
  exact ⟨V, hVC.trans hCW |>.trans hWU⟩

noncomputable section

theorem isClopen_unitary_identityFiber
    {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (ρ : G →* E ≃ₗᵢ[ℂ] E) (hρ : ∀ v, Continuous (fun g ↦ ρ g v))
    {n : ℕ} (hn : n ≠ 0) (hpow : ∀ g : G, g ^ n = 1) :
    IsClopen {g : G | ρ g = 1} := by
  let r : G →* (E →L[ℂ] E) :=
    { toFun := fun g ↦ (ρ g).toContinuousLinearEquiv.toContinuousLinearMap
      map_one' := by
        ext v
        exact congrArg (fun e : E ≃ₗᵢ[ℂ] E ↦ e v) ρ.map_one
      map_mul' := by
        intro g h
        ext v
        exact congrArg (fun e : E ≃ₗᵢ[ℂ] E ↦ e v) (ρ.map_mul g h) }
  have he : {g : G | ρ g = 1} = {g : G | r g = 1} := by
    ext g
    constructor
    · intro hg
      change (ρ g).toContinuousLinearEquiv.toContinuousLinearMap = 1
      rw [hg]
      rfl
    · intro hg
      apply LinearIsometryEquiv.ext
      intro v
      exact congrArg (fun T : E →L[ℂ] E ↦ T v) hg
  rw [he]
  have hr : Continuous r := continuous_clm_apply.mpr hρ
  exact ⟨isClosed_singleton.preimage hr,
    CompactRegularTorsion.isOpen_identityFiber_finiteDimensional r hρ hn hpow⟩

theorem connectedComponent_one_eq_singleton
    (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [IsTopologicalGroup G] {n : ℕ} (hn : n ≠ 0) (hpow : ∀ g : G, g ^ n = 1) :
    connectedComponent (1 : G) = {1} := by
  classical
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let μ : MeasureTheory.Measure G := MeasureTheory.Measure.haarMeasure ⊤
  letI : MeasureTheory.IsProbabilityMeasure μ :=
    ⟨MeasureTheory.Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩
  apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr mem_connectedComponent)
  intro g hg
  by_contra hne
  obtain ⟨W, hfin, hW, hneW⟩ :=
    ReasLib.FiniteDimensionalSeparation.regularL2_finiteDimensional_separation μ hne
  letI := hfin
  let ρ := ReasLib.FiniteDimensionalSeparation.restrict
    (ReasLib.CompactRegular.regularL2Hom μ) W hW
  have hc : ∀ v, Continuous (fun g ↦ ρ g v) :=
    ReasLib.FiniteDimensionalSeparation.stronglyContinuous_restrict _
      (ReasLib.CompactRegular.stronglyContinuous_regularL2 μ) W hW
  have hcl := isClopen_unitary_identityFiber ρ hc hn hpow
  exact hneW (hcl.connectedComponent_subset (by simp) hg)

theorem totallyDisconnectedSpace_of_compact_t2_exponent
    (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [IsTopologicalGroup G] {n : ℕ} (hn : n ≠ 0) (hpow : ∀ g : G, g ^ n = 1) :
    TotallyDisconnectedSpace G :=
  totallyDisconnectedSpace_iff_connectedComponent_one.mpr
    (connectedComponent_one_eq_singleton G hn hpow)

theorem connectedComponent_zero_eq_singleton
    (G : Type*) [AddGroup G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [IsTopologicalAddGroup G] {n : ℕ} (hn : n ≠ 0) (hsmul : ∀ g : G, n • g = 0) :
    connectedComponent (0 : G) = {0} := by
  letI : T2Space (Multiplicative G) := inferInstanceAs (T2Space G)
  exact connectedComponent_one_eq_singleton (Multiplicative G) hn hsmul

theorem totallyDisconnectedSpace_of_compact_t2_annihilated
    (G : Type*) [AddGroup G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [IsTopologicalAddGroup G] {n : ℕ} (hn : n ≠ 0) (hsmul : ∀ g : G, n • g = 0) :
    TotallyDisconnectedSpace G :=
  totallyDisconnectedSpace_iff_connectedComponent_zero.mpr
    (connectedComponent_zero_eq_singleton G hn hsmul)

end

end FiniteExponent
