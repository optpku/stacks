# Equation 15.63.0.2 integration

This chapter file recalls the inverse component of the canonical scalar-extension tensor
comparison for tag `068I`.

## API design reasons

| Recalled API | Design reason |
|---|---|
| `DerivedExtension.Tensor.comparisonIsoApp` | Reuses the canonical two-variable scalar-extension comparison instead of defining a source-specific isomorphism. |
| `.symm` orientation | Matches the source equation: tensor after extending both factors maps to extension of the original derived tensor. |

The two derived objects are explicit because they determine the component. The chapter facade has
no proof unit; all construction and invertibility debt belongs to the ReasLib scalar-extension
tensor owner.
