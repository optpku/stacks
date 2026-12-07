# API Rationale: Lemma 15.112.3

| Recalled API | Design reason |
|---|---|
| `IsExtensionOfDiscreteValuationRings.ramificationIndex_algebra_tower` | Ramification indices multiply across a canonical DVR algebra tower. |
| `IsExtensionOfDiscreteValuationRings.residueDegree_algebra_tower` | Residue degrees multiply independently across the same tower. |

The invariants have separate multiplicativity theorems because downstream arguments often use only
one.  Tower and extension structures remain canonical instances, with no chosen uniformizers or
residue bases.
