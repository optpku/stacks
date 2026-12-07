# Integration Note: Lemma 15.66.3

The chapter file is a `087Q` recall facade and contains no proof body.

| Recalled API | Design reason |
|---|---|
| `TensorComparison.homComparison` | Provides the concrete Hom comparison independently of its invertibility theorem. |
| `TensorComparison.extComparison` | Provides the concrete Ext comparison in every degree. |
| `TensorComparison.rTensorHomToHomRTensor_bijective_of_finitePresentation` | Exposes the underlying linear-algebra engine for non-categorical consumers. |
| `TensorComparison.homComparison_isIso_of_finitePresentation` | Gives the finite-presentation/flat Hom statement in the categorical form used here. |
| `TensorComparison.extComparison_isIso_of_isMPseudoCoherent` | Keeps the exact `i < m` pseudo-coherent range visible. |

All deferred propositions and concrete-data audits are recorded in the TensorComparison owner debt.
