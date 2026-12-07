module

public import ReasLib.RepresentationTheory.Continuous.FiniteDimensionalSeparation
public import ReasLib.RepresentationTheory.Continuous.CompactRegular.ContinuousFunctions
public import ReasLib.Topology.Algebra.Group.FiniteExponent.OpenSubgroup

@[expose] public section

open Set Filter Topology TopologicalSpace MeasureTheory

namespace CompactAbelian

/-- A compact Hausdorff group of positive bounded exponent is totally disconnected.
Finite-dimensional subrepresentations of the regular representation supply open
kernels separating the identity from every other point. -/
theorem totallyDisconnectedSpace_of_pow_eq_one
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] {n : ℕ} (hn : 0 < n)
    (hexp : ∀ g : G, g ^ n = 1) : TotallyDisconnectedSpace G := by
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let K : PositiveCompacts G := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let μ : Measure G := Measure.haarMeasure K
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  apply totallyDisconnectedSpace_iff_connectedComponent_one.mpr
  apply Set.Subset.antisymm
  · intro g hg
    change g = 1
    by_contra hne
    obtain ⟨W, hfin, hW, hneW⟩ :=
      ReasLib.FiniteDimensionalSeparation.regularL2_finiteDimensional_separation μ hne
    letI : FiniteDimensional ℂ W := hfin
    let r := ReasLib.FiniteDimensionalSeparation.restrict
      (ReasLib.CompactRegular.regularL2Hom μ) W hW
    let ρ : G →* (W →L[ℂ] W) :=
      { toFun := fun g => (r g).toContinuousLinearEquiv.toContinuousLinearMap
        map_one' := by ext x; simp
        map_mul' := by
          intro a b
          apply ContinuousLinearMap.ext
          intro x
          exact congrArg (fun e : W ≃ₗᵢ[ℂ] W => e x) (r.map_mul a b) }
    have hρ : ∀ x, Continuous (fun g => ρ g x) :=
      ReasLib.FiniteDimensionalSeparation.stronglyContinuous_restrict _
        (ReasLib.CompactRegular.stronglyContinuous_regularL2 μ) W hW
    have hopen : IsOpen {g : G | r g = 1} := by
      have he : {g : G | r g = 1} = {g : G | ρ g = 1} := by
        ext g
        constructor
        · intro h; change (r g).toContinuousLinearEquiv.toContinuousLinearMap = 1
          rw [h]; rfl
        · intro h
          apply LinearIsometryEquiv.ext
          intro x
          exact congrArg (fun f : W →L[ℂ] W => f x) h
      rw [he]
      exact CompactRegularTorsion.isOpen_identityFiber_finiteDimensional ρ hρ hn.ne' hexp
    let V : OpenSubgroup G := ⟨r.ker, hopen⟩
    exact hneW (V.isClopen.connectedComponent_subset V.one_mem hg)
  · exact Set.singleton_subset_iff.mpr mem_connectedComponent

/-- Additive bounded-exponent interface, with no separation assumption on characters. -/
theorem totallyDisconnectedSpace_of_nsmul_eq_zero
    (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] {n : ℕ} (hn : 0 < n)
    (hexp : ∀ g : G, n • g = 0) : TotallyDisconnectedSpace G := by
  letI : T2Space (Multiplicative G) := ‹T2Space G›
  exact totallyDisconnectedSpace_of_pow_eq_one (Multiplicative G) hn hexp

/-- The existing compact topology admits open additive subgroups in every zero neighborhood. -/
theorem nonarchimedean_of_nsmul_eq_zero
    (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] {n : ℕ} (hn : 0 < n)
    (hexp : ∀ g : G, n • g = 0) : NonarchimedeanAddGroup G := by
  letI := totallyDisconnectedSpace_of_nsmul_eq_zero G hn hexp
  exact FiniteExponent.nonarchimedean_of_compact_t2_totallyDisconnected G

/-- The open additive subgroups form a basis of the zero-neighborhood filter. -/
theorem nhds_zero_hasBasis_of_nsmul_eq_zero
    (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] {n : ℕ} (hn : 0 < n)
    (hexp : ∀ g : G, n • g = 0) :
    (𝓝 (0 : G)).HasBasis (fun _ : OpenAddSubgroup G => True) (fun V => (V : Set G)) := by
  letI := nonarchimedean_of_nsmul_eq_zero G hn hexp
  constructor
  intro U
  constructor
  · intro hU
    obtain ⟨V, hV⟩ := NonarchimedeanAddGroup.is_nonarchimedean U hU
    exact ⟨V, trivial, hV⟩
  · rintro ⟨V, _, hV⟩
    exact mem_of_superset (V.isOpen.mem_nhds V.zero_mem) hV

end CompactAbelian
