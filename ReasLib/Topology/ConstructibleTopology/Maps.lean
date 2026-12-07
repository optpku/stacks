module

public import ReasLib.Topology.ConstructibleTopology.Spectral

/-!
# Spectral Maps and Constructible Topologies

This module records how a spectral map acts on constructible topologies and
constructible subsets.
-/

@[expose] public section

universe u v

open Set TopologicalSpace Topology

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y}

namespace IsSpectralMap

/-- A spectral map is continuous for constructible topologies. -/
@[stacks 0A2S "constructible-topology continuity"]
theorem continuous_constructibleTopology (hf : IsSpectralMap f) :
    Continuous[constructibleTopology X, constructibleTopology Y] f := by
  apply continuous_generateFrom_iff.mpr
  intro U hU
  rcases hU with h | h
  · exact (hf.isCompact_preimage_of_isOpen h.1 h.2).isOpen_constructibleTopology_of_isOpen
      (h.1.preimage hf.continuous)
  · have hc : IsCompact (f ⁻¹' U)ᶜ := by
      simpa using hf.isCompact_preimage_of_isOpen h.1.isOpen_compl h.2
    exact hc.isOpen_constructibleTopology_of_isClosed (h.1.preimage hf.continuous)

/-- A spectral map between spectral spaces pulls constructible subsets back to
constructible subsets. -/
theorem isConstructible_preimage [SpectralSpace X] [SpectralSpace Y]
    (hf : IsSpectralMap f) {s : Set Y} (hs : IsConstructible s) :
    IsConstructible (f ⁻¹' s) := by
  apply isConstructible_iff_isClopen_constructibleTopology.mpr
  exact @IsClopen.preimage X Y (constructibleTopology X) (constructibleTopology Y) s
    hs.isClopen_constructibleTopology f hf.continuous_constructibleTopology

/-- Every fiber of a spectral map between spectral spaces is compact. -/
@[stacks 0A2S "compact fibers"]
theorem isCompact_fiber [SpectralSpace X] [SpectralSpace Y]
    (hf : IsSpectralMap f) (y : Y) :
    IsCompact (f ⁻¹' ({y} : Set Y)) := by
  letI : @CompactSpace X (constructibleTopology X) := constructibleTopology_compactSpace
  letI : @T2Space Y (constructibleTopology Y) := constructibleTopology_t2Space
  have hc : @IsCompact X (constructibleTopology X) (f ⁻¹' ({y} : Set Y)) :=
    @IsClosed.isCompact X (constructibleTopology X) _ inferInstance
      (@IsClosed.preimage X Y (constructibleTopology X) (constructibleTopology Y) f
        hf.continuous_constructibleTopology _
        (@isClosed_singleton Y (constructibleTopology Y) inferInstance y))
  simpa using @IsCompact.image X X (constructibleTopology X) inferInstance _ id hc
    continuous_from_constructibleTopology

/-- The range of a spectral map between spectral spaces is closed in the
constructible topology. -/
@[stacks 0A2S "constructibly closed range"]
theorem isClosed_range_constructibleTopology [SpectralSpace X] [SpectralSpace Y]
    (hf : IsSpectralMap f) :
    IsClosed[constructibleTopology Y] (range f) := by
  letI : @CompactSpace X (constructibleTopology X) := constructibleTopology_compactSpace
  letI : @T2Space Y (constructibleTopology Y) := constructibleTopology_t2Space
  exact @IsCompact.isClosed Y (constructibleTopology Y) inferInstance _
    (@isCompact_range X Y (constructibleTopology X) (constructibleTopology Y) inferInstance f
      hf.continuous_constructibleTopology)

end IsSpectralMap

namespace Continuous

/-- For spectral spaces, a continuous map is spectral exactly when it is
continuous for the constructible topologies. -/
@[stacks 0G1J]
theorem isSpectralMap_iff_constructibleTopology [SpectralSpace X] [SpectralSpace Y]
    (hf : Continuous f) :
    IsSpectralMap f ↔ Continuous[constructibleTopology X, constructibleTopology Y] f := by
  refine ⟨IsSpectralMap.continuous_constructibleTopology, fun h ↦ ⟨hf, ?_⟩⟩
  intro U hU hUc
  letI : @CompactSpace X (constructibleTopology X) := constructibleTopology_compactSpace
  have hc : @IsCompact X (constructibleTopology X) (f ⁻¹' U) :=
    @IsClosed.isCompact X (constructibleTopology X) _ inferInstance
      (@IsClosed.preimage X Y (constructibleTopology X) (constructibleTopology Y) f h U
        (hUc.isConstructible hU).isClopen_constructibleTopology.1)
  simpa using @IsCompact.image X X (constructibleTopology X) inferInstance _ id hc
    continuous_from_constructibleTopology

end Continuous
