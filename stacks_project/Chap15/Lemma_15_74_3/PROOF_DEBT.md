# API Rationale: Lemma 15.74.3

| Recalled API | Design reason |
|---|---|
| `InternalHom.TensorRight.comparisonOf` | Canonical comparison between tensoring on the right and the derived internal-Hom construction. |
| `InternalHom.TensorRight.comparisonOf_spec` | Gives the component specification needed to identify the source-facing map. |
| `InternalHom.TensorRight.comparisonOf_natural_tensor` | Naturality in the tensor variable. |
| `InternalHom.TensorRight.comparisonOf_natural_middle` | Naturality in the middle RHom variable. |
| `InternalHom.TensorRight.comparisonOf_natural_target` | Naturality in the target variable. |
| `InternalHom.compOf_natural_target` | Shared target-naturality bridge for composing the comparison with another internal-Hom map. |

The owner separates the comparison datum from its naturality propositions; the chapter is a pure
recall and introduces no local derived tensor choice.
