# Lemma 15.28.6 API rationale

This entry is a recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `KoszulComplex.Family.scalarHomotopyZero` | Specializes the generic left-wedge homotopy to a standard basis vector and hence multiplication by a family member. |
| `KoszulComplex.Family.span_le_annihilator` | Collects all generatorwise homotopies into the ideal-level homology annihilator statement. |
| `HomologicalComplex.Homology.map_smulId_eq_zero_of_nullHomotopy` | Supplies the generic homology-map consequence of a null-homotopy. |
| `HomologicalComplex.Homology.mem_annihilator_of_nullHomotopy` | Supplies its elementwise annihilator form. |
| `HomologicalComplex.Homology.span_le_annihilator_of_nullHomotopy` | Supplies the generic ideal-span aggregation used by the family specialization. |

The chapter recalls both the specialized result and its reusable homological
primitives so later proofs do not rebuild the bridge.
