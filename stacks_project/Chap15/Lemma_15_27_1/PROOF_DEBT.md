# Lemma 15.27.1 API rationale

This entry is a recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `AdicCompletion.directSumToPi` | Names the canonical comparison from the completed arbitrary-rank free module to the product; its data has no `sorryAx`. |
| `AdicCompletion.directSumToPi_universallyInjective` | Exposes the tensor-stable injectivity conclusion required by later flatness arguments. |
| `AdicCompletion.directSumToPi_of` | Supplies the pointwise dense-submodule computation. |
| `AdicCompletion.directSumToPi_comp_of` | Supplies the same computation as a linear-map identity for categorical composition. |

Both elementwise and bundled specifications are retained because they serve
different consumers; they do not define competing comparison maps.
