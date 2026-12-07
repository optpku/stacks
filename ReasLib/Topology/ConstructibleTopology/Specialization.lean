module

public import ReasLib.Topology.ConstructibleTopology.Spectral

/-!
# Specialization-Stable Constructible-Topology Sets

This module relates patch-closed and patch-open subsets of a spectral space to
ordinary specialization and generalization stability.
-/

@[expose] public section

universe u

open Set TopologicalSpace Topology

variable {X : Type u} [TopologicalSpace X]

namespace IsClosed

/-- A point in the ordinary closure of a constructibly closed subset is a
specialization of a point of that subset. -/
@[stacks 0903 "specialization from a constructibly closed subset"]
theorem exists_specializingPoint_of_mem_closure [SpectralSpace X]
    {E : Set X} (hE : IsClosed[constructibleTopology X] E) {x : X}
    (hx : x ∈ closure E) :
    ∃ y ∈ E, y ⤳ x := by
  letI : @CompactSpace X (constructibleTopology X) := constructibleTopology_compactSpace
  let B : Set (Set X) := {U | IsOpen U ∧ IsCompact U ∧ x ∈ U}
  have hEc : @IsCompact X (constructibleTopology X) E :=
    @IsClosed.isCompact X (constructibleTopology X) _ inferInstance hE
  have hfinite : ∀ F ⊆ B, F.Finite → (E ∩ ⋂₀ F).Nonempty := by
    intro F hFB hF
    have hFo : IsOpen (⋂₀ F) := hF.isOpen_sInter fun U hU ↦ (hFB hU).1
    have hxF : x ∈ ⋂₀ F := mem_sInter.mpr fun U hU ↦ (hFB hU).2.2
    obtain ⟨y, hyF, hyE⟩ := mem_closure_iff.mp hx (⋂₀ F) hFo hxF
    exact ⟨y, hyE, hyF⟩
  obtain ⟨y, hyE, hyB⟩ := @IsCompact.nonempty_inter_sInter X (constructibleTopology X) E hEc B
    (fun U hU ↦ (hU.2.1.isConstructible hU.1).isClopen_constructibleTopology.1) hfinite
  refine ⟨y, hyE, specializes_iff_forall_open.mpr fun U hU hxU ↦ ?_⟩
  obtain ⟨V, ⟨hVo, hVc⟩, hxV, hVU⟩ :=
    PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hxU hU
  exact hVU (mem_sInter.mp hyB V ⟨hVo, hVc, hxV⟩)

/-- A constructibly closed specialization-stable subset of a spectral space is
closed in the original topology. -/
@[stacks 0903 "specialization-stable patch closed subsets"]
theorem isClosed_of_constructibleTopology_of_stableUnderSpecialization [SpectralSpace X]
    {E : Set X} (hE : IsClosed[constructibleTopology X] E)
    (hE_spec : StableUnderSpecialization E) :
    IsClosed E := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hE.exists_specializingPoint_of_mem_closure hx
  exact hE_spec hyx hy

end IsClosed

namespace IsOpen

/-- A constructibly open generalization-stable subset of a spectral space is
open in the original topology. -/
@[stacks 0903 "generalization-stable patch open subsets"]
theorem isOpen_of_constructibleTopology_of_stableUnderGeneralization [SpectralSpace X]
    {E : Set X} (hE : IsOpen[constructibleTopology X] E)
    (hE_gen : StableUnderGeneralization E) :
    IsOpen E := by
  have hEc : IsClosed[constructibleTopology X] Eᶜ :=
    @IsOpen.isClosed_compl X (constructibleTopology X) E hE
  have hclosed : IsClosed Eᶜ :=
    hEc.isClosed_of_constructibleTopology_of_stableUnderSpecialization hE_gen.compl
  exact isClosed_compl_iff.mp hclosed

end IsOpen
