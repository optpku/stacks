# Baire and open-mapping APIs: design and proof debt

| Declaration | Design reason |
| --- | --- |
| `baireSpace_of_complete_countablyGenerated_nhds_zero_topologicalAddGroup` | Derives the canonical `BaireSpace` instance from completeness and a countably generated neighborhood filter at zero, without requiring linear topology. |
| `dense_iInter_open_of_complete_countablyGenerated_nhds_zero_topologicalAddGroup` | Exposes the countable open-dense intersection theorem at the same weakest topological-group level. |
| `dense_iInter_open_of_complete_linearlyTopologizedAddGroup` | Gives the source-facing specialization for linearly topologized abelian groups. |
| `AddSubgroup.exists_isOpen_of_iUnion_eq_univ` | Converts a countable closed-subgroup cover into the open-subgroup conclusion used by open mapping. |
| `ContinuousAddMonoidHom.isOpenMap_xor_exists_nowhereDense_image` | States the exclusive open-map/nowhere-dense-image dichotomy for a continuous additive homomorphism. |

The Baire theorem is registered as an instance at priority 100 because the
hypotheses determine a canonical Prop-valued `BaireSpace`; it selects no
topology, uniformity, sequence, or point. The linear-topology specialization is
kept separate so the generic result remains reusable.

The open-mapping theorem uses `Xor`, not a bare disjunction, because openness
and the nowhere-dense obstruction are mutually exclusive. The obstruction is
an `OpenAddSubgroup`, the exact structured input needed downstream; no subgroup
is selected outside the existential Prop.

## Exact proof-unit manifest

The following five declaration bodies are exactly `:= sorry`:

1. `baireSpace_of_complete_countablyGenerated_nhds_zero_topologicalAddGroup` in `ReasLib/Topology/Algebra/Baire.lean`
2. `dense_iInter_open_of_complete_countablyGenerated_nhds_zero_topologicalAddGroup` in `ReasLib/Topology/Algebra/Baire.lean`
3. `dense_iInter_open_of_complete_linearlyTopologizedAddGroup` in `ReasLib/Topology/Algebra/Baire.lean`
4. `AddSubgroup.exists_isOpen_of_iUnion_eq_univ` in `ReasLib/Topology/Algebra/Baire.lean`
5. `ContinuousAddMonoidHom.isOpenMap_xor_exists_nowhereDense_image` in `ReasLib/Topology/Algebra/OpenMapping.lean`
