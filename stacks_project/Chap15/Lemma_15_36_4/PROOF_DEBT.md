# Lemma 15.36.4 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `AddSubgroup.exists_isOpen_of_iUnion_eq_univ` | States the countable closed-subgroup cover result directly in the namespace of the covered subgroups. |

The index type `PNat` represents the source's countable family. The theorem
returns existence of an open member as a Prop and does not choose a persistent
index or alter the topology.
