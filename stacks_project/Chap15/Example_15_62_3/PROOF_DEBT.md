# Example 15.62.3 integration

This facade recalls the flat base-change Tor spectral-sequence owner and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `BaseChange.existsBaseChange` | Existence takes all three flatness facts explicitly because they are hypotheses of this comparison, not canonical global instances. |
| `BaseChange.IsBaseChange` | The aggregate contract keeps the necessary restriction between module categories explicit while hiding no type-changing cast. |
| `BaseChange.IsBaseChange.pageTwoIso` | A dedicated projection exposes the base-changed page-two identification without unpacking the convergence contract. |
| `BaseChange.IsBaseChange.converges` | Convergence is a separate projection because it can be consumed independently of page calculations. |
| `BaseChange.pageTwo` | The page is owned in `ModuleCat A'`, preserving the scalar action required by the source formula. |
| `BaseChange.abutment` | The abutment retains the canonical tensor-product-algebra action on base-changed Tor instead of erasing to additive groups. |
