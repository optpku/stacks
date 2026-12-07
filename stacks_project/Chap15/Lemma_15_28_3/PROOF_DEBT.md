# Lemma 15.28.3 API rationale

This entry is a recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `KoszulComplex.commMonMap` | Bundles the canonical Koszul chain map with its unit and multiplication laws. |
| `KoszulComplex.map` | Retains access to the underlying chain-map owner for nonmultiplicative consumers. |
| `KoszulComplex.commMonMap_hom` | States that forgetting multiplication recovers that chain map. |
| `KoszulComplex.commMonMap_hom_f` | Gives its degreewise exterior-power component. |

The compatibility equation for the input linear map remains explicit because
it is a property of that chosen map, not a typeclass.
