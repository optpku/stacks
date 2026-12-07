# 15.61.0.1 integration

This facade recalls generic pushout derived-extension comparison data and its tensor-product
specialization; it has no proof unit.

| Recalled API | Design reason |
|---|---|
| `Pushout.DerivedExtension.TensorProduct.comparison` | The natural transformation matches the source tensor-product pushout while reusing the generic comparison construction. |
| `Pushout.DerivedExtension.TensorProduct.comparisonApp` | The objectwise component is separately available for formulas without repeatedly projecting from the natural transformation. |
| `Pushout.DerivedExtension.comparison` | The generic data owner applies to arbitrary pushout squares and prevents tensor-product notation from narrowing the core API. |
| `Pushout.DerivedExtension.routeIso` | The explicit route isomorphism documents how the derived map arises from the module-level pushout path and centralizes coherence data. |

Owner data and its universal-property debt remain in the Pushout Comparison leaf.
