# Integration Note: Lemma 15.66.4

This file specializes the reusable flat scalar-extension comparison owner to `algebraMap R S`.
It introduces no local comparison map or proof unit.

| Recalled API | Design reason |
|---|---|
| `FlatTensorComparison.homComparison` | Owns the explicit tensor-shaped Hom base-change map. |
| `FlatTensorComparison.extComparison` | Owns the explicit flat Ext base-change map, including its flatness witness. |
| `homComparison_isIso_of_finitePresentation` | Encodes exactly clause (1)'s finite-presentation hypothesis. |
| `extComparison_isIso_of_isMPseudoCoherent` | Encodes clause (2)'s sharp degree cutoff. |
| `extComparison_isIso_of_isNoetherianRing_of_finite` | Avoids repeating the Noetherian finite-to-pseudo-coherent conversion in the final assertion. |

The owner is formulated for its canonical comparison construction; the chapter facade adds only
the `087R` source specialization and cross-reference metadata.
