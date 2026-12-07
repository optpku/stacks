module

public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Constructible Topology of Spectral Spaces

This module records separation, disconnectedness, and compactness properties
of the constructible topology on a spectral space.
-/

@[expose] public section

universe u

open Set TopologicalSpace Topology

variable {X : Type u} [TopologicalSpace X]

namespace Topology

/-- A constructible subset of a spectral space is clopen in its constructible
topology. -/
theorem IsConstructible.isClopen_constructibleTopology [SpectralSpace X]
    {s : Set X} (hs : IsConstructible s) :
    @IsClopen X (constructibleTopology X) s := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hU hUc =>
    have hc : IsCompact Uᶜᶜ := by simpa using hUc.isCompact
    exact ⟨(@isOpen_compl_iff X U (constructibleTopology X)).mp
      (hc.isOpen_constructibleTopology_of_isClosed hU.isClosed_compl),
      hUc.isCompact.isOpen_constructibleTopology_of_isOpen hU⟩
  | union s hs t ht hs' ht' => exact @IsClopen.union X (constructibleTopology X) s t hs' ht'
  | compl s hs hs' => exact @IsClopen.compl X (constructibleTopology X) s hs'

/-- Constructible subsets of a spectral space are exactly the clopen subsets
for its constructible topology. -/
@[stacks 0901 "constructible subsets are patch clopen"]
theorem isConstructible_iff_isClopen_constructibleTopology [SpectralSpace X]
    {s : Set X} :
    IsConstructible s ↔ @IsClopen X (constructibleTopology X) s := by
  refine ⟨IsConstructible.isClopen_constructibleTopology, fun hs ↦ ?_⟩
  letI : @CompactSpace X (constructibleTopology X) :=
    @Function.Surjective.compactSpace (WithConstructibleTopology X) X _
      (constructibleTopology X) _ (WithTopology.continuous_ofTopology _)
      (compactSpace_withConstructibleTopology (X := X)) (WithTopology.ofTopology_surjective _)
  let B := (fun f : Set (Set X) ↦ ⋂₀ f) ''
    {f | f.Finite ∧ f ⊆ constructibleTopologySubbasis X}
  have hB : @IsTopologicalBasis X (constructibleTopology X) B :=
    @isTopologicalBasis_of_subbasis X (constructibleTopology X) _ rfl
  have hBc : ∀ U ∈ B, IsConstructible U := by
    rintro U ⟨F, ⟨hF, hFB⟩, rfl⟩
    refine IsConstructible.sInter hF fun V hV ↦ ?_
    rcases hFB hV with h | h
    · exact h.2.isConstructible h.1
    · exact IsConstructible.of_compl (h.2.isConstructible h.1.isOpen_compl)
  have hBr : @IsTopologicalBasis X (constructibleTopology X)
      (range (fun U : B ↦ (U : Set X))) := by simpa using hB
  have hc : @IsCompact X (constructibleTopology X) s :=
    @IsClosed.isCompact X (constructibleTopology X) s inferInstance hs.1
  obtain ⟨F, hF, hFs⟩ :=
    @eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open X B
      (constructibleTopology X) _ hBr s hc hs.2
  rw [hFs]
  exact IsConstructible.biUnion hF fun U _ ↦ hBc U U.2

end Topology

namespace WithConstructibleTopology

/-- The constructible topology of a spectral space is totally separated. -/
@[stacks 0901 "total separation"]
instance totallySeparatedSpace [SpectralSpace X] :
    TotallySeparatedSpace (WithConstructibleTopology X) := by
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro x y hxy
  have hne : x.ofTopology ≠ y.ofTopology :=
    fun h ↦ hxy ((WithTopology.ofTopology_injective _) h)
  obtain ⟨U, hU, hxyU⟩ := exists_isOpen_xor_mem hne
  rcases hxyU with h | h
  · obtain ⟨V, ⟨hVo, hVc⟩, hxV, hVU⟩ :=
      PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open h.1 hU
    exact ⟨WithTopology.ofTopology ⁻¹' V,
      @IsClopen.preimage (WithConstructibleTopology X) X _ (constructibleTopology X) V
        (hVc.isConstructible hVo).isClopen_constructibleTopology _
        (WithTopology.continuous_ofTopology _), hxV, fun hyV ↦ h.2 (hVU hyV)⟩
  · obtain ⟨V, ⟨hVo, hVc⟩, hyV, hVU⟩ :=
      PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open h.1 hU
    have hV : IsClopen (WithTopology.ofTopology ⁻¹' V : Set (WithConstructibleTopology X)) :=
      @IsClopen.preimage (WithConstructibleTopology X) X _ (constructibleTopology X) V
        (hVc.isConstructible hVo).isClopen_constructibleTopology _
        (WithTopology.continuous_ofTopology _)
    exact ⟨(WithTopology.ofTopology ⁻¹' V)ᶜ, hV.compl,
      (fun hxV ↦ h.2 (hVU hxV)), fun hyVc ↦ hyVc hyV⟩

end WithConstructibleTopology

/-- The constructible topology of a spectral space is Hausdorff. -/
@[stacks 0901 "Hausdorffness"]
theorem constructibleTopology_t2Space [SpectralSpace X] :
    @T2Space X (constructibleTopology X) := by
  let t := constructibleTopology X
  haveI : TotallySeparatedSpace (WithTopology X t) := inferInstance
  letI : TopologicalSpace X := t
  exact T2Space.of_injective_continuous (WithTopology.toTopology_injective t)
    (WithTopology.continuous_toTopology t)

/-- The constructible topology of a spectral space is totally disconnected. -/
@[stacks 0901 "total disconnectedness"]
theorem constructibleTopology_totallyDisconnectedSpace [SpectralSpace X] :
    @TotallyDisconnectedSpace X (constructibleTopology X) := by
  let t := constructibleTopology X
  haveI : TotallySeparatedSpace (WithTopology X t) := inferInstance
  letI : TopologicalSpace X := t
  exact ⟨isTotallyDisconnected_of_image (WithTopology.continuous_toTopology t).continuousOn
    (WithTopology.toTopology_injective t) (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

/-- The constructible topology of a spectral space is compact.
This adapter transfers Mathlib's `compactSpace_withConstructibleTopology` instance
(the canonical owner of the quasi-compactness clause of tag 0901) from the type
synonym to an explicit topology argument. -/
theorem constructibleTopology_compactSpace [SpectralSpace X] :
    @CompactSpace X (constructibleTopology X) :=
  @Function.Surjective.compactSpace (WithConstructibleTopology X) X _
    (constructibleTopology X) _ (WithTopology.continuous_ofTopology _)
    (compactSpace_withConstructibleTopology (X := X)) (WithTopology.ofTopology_surjective _)

/-- The constructible topology refines the original topology of any prespectral space. -/
theorem continuous_from_constructibleTopology [PrespectralSpace X] :
    Continuous[constructibleTopology X, inferInstance] (id : X → X) := by
  apply (@IsTopologicalBasis.continuous_iff X X (constructibleTopology X)
    inferInstance _ PrespectralSpace.isTopologicalBasis id).mpr
  intro U hU
  exact hU.2.isOpen_constructibleTopology_of_isOpen hU.1
