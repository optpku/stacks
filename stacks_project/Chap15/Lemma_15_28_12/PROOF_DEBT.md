# Lemma 15.28.12 API rationale

This entry is a recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `KoszulComplex.Family.appendIsoTensor` | Gives the source-facing tensor decomposition for concatenated finite families. |
| `KoszulComplex.DirectSum.isoTensor` | Owns the more general coproduct-linear-form theorem. |
| `KoszulComplex.Family.appendLinearEquiv` | Makes the finite-coordinate concatenation explicit and auditable. |
| `KoszulComplex.Family.appendCoprodIso` | Separates coordinate reindexing from the direct-sum/tensor comparison. |

The final isomorphism is a composition of named explicit isomorphisms, not an
inverse chosen from a bijectivity proof.
