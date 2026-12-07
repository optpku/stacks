# Lemma 15.51.13 integration

The chapter directly recalls the canonical law instance and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `FieldAlgebraProperty.geometricallySerreR.formalFiberLaws` | The owner tests `SerreConditionR` after every finite-dimensional ground-field extension, preserving the geometric source semantics rather than weakening it to the original algebra alone. |

The five `#synth` checks are the projection contract for the bundled law instance: each generic
permanence theorem may request only the one parent law it needs.
