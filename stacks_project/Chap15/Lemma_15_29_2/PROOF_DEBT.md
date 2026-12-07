# Lemma 15.29.2 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `LocalizedModule.Away.Cech.Alternating.Tensor.extendedIso` | Gives exactly the textbook statement that the coefficient-module extended complex is the ring-valued complex tensored by `M`. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.codomainLinearEquiv` | Owns the concrete localization-product equivalence underlying the comparison. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.conerveIso` | Records the cosimplicial comparison before alternating cofaces are applied. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.complexIso` | Records the ordinary alternating-complex comparison separately from the degree-zero augmentation. |

The final isomorphism is assembled from named explicit components. No
chapter-local tensor action, `ULift`, or inverse selected from bijectivity is
introduced.

