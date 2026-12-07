# API Rationale: Lemma 15.74.5

| Recalled API | Design reason |
|---|---|
| `InternalHom.TensorLeft.comparisonOf` | Canonical tensor-left comparison in the fixed-right derived tensor model. |
| `InternalHom.TensorLeft.comparisonOf_natural_tensor` | Naturality in the tensor input. |
| `InternalHom.TensorLeft.comparisonOf_natural_target` | Naturality in the RHom target. |
| `InternalHom.TensorLeft.comparisonOf_natural_source` | Naturality in the left source variable. |

The chapter remains a thin source bridge; all comparison maps and naturality laws are owned by the
`InternalHom.TensorLeft` namespace.
