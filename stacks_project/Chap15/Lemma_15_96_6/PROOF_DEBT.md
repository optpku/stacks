# API Rationale: Lemma 15.96.6

| Recalled API | Design reason |
|---|---|
| `CochainComplex.BerthelotOgus.Int.toBockstein` | The canonical comparison from eta reduction to the Bockstein complex is explicit chain-map data. |
| `CochainComplex.BerthelotOgus.Int.toHomology_comm_operator` | The commutation equation proves the comparison respects the two differential/operator presentations. |
| `CochainComplex.BerthelotOgus.Int.toBockstein_quasiIso_of_nonZeroDivisor` | Under regularity, the canonical map is a quasi-isomorphism; the theorem does not replace it with an opaque equivalence. |

The map is primitive, its defining square is public, and quasi-isomorphism is a separate property.
Regularity and termwise torsion-freeness remain explicit because they are not canonical global
instances for the selected element and complex.
