# Complete admissible and adic rings: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `TopologicalRing.IsAdmissibleRing` | Extends pre-admissibility with exactly separatedness and additive-uniform completeness. |
| `TopologicalRing.instT2Space` | Exposes separatedness as the canonical topology instance. |
| `TopologicalRing.instCompleteSpace` | Exposes completeness for the canonical right additive uniformity. |
| `TopologicalRing.IsAdicRing` | Records existence of an ideal defining the topology for which the ring is adically complete. |
| `TopologicalRing.complete_space_and_t2_of_is_adic_complete` | Isolates the bridge from one complete defining ideal to ambient completeness and separatedness. |
| `TopologicalRing.instIsPreadicRing` | Forgets completeness while retaining the defining adic ideal property. |
| `TopologicalRing.instT2SpaceOfIsAdicRing` | Derives ambient separatedness directly from the adic-ring class. |
| `TopologicalRing.instCompleteSpaceOfIsAdicRing` | Derives ambient additive completeness directly from the adic-ring class. |
| `TopologicalRing.instIsAdmissibleRing` | Packages the canonical implication from adic to admissible. |

The two classes are Prop-valued. In particular, `IsAdicRing` does not expose a
chosen ideal as computational data. The completeness instance is pinned to
`IsTopologicalAddGroup.rightUniformSpace`, matching the uniformity actually
used by the Baire and open-mapping owners.

## Exact proof-unit manifest

The following seven declarations in
`ReasLib/RingTheory/Topology/Adic/Complete.lean` have bodies exactly `:= sorry`:

1. `TopologicalRing.instT2Space`
2. `TopologicalRing.instCompleteSpace`
3. `TopologicalRing.complete_space_and_t2_of_is_adic_complete`
4. `TopologicalRing.instIsPreadicRing`
5. `TopologicalRing.instT2SpaceOfIsAdicRing`
6. `TopologicalRing.instCompleteSpaceOfIsAdicRing`
7. `TopologicalRing.instIsAdmissibleRing`
