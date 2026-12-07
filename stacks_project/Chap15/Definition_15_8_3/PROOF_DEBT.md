# Definition 15.8.3 API

This leaf recalls the intrinsic Fitting-ideal owner and its presentation interface.

| Checked API | Design reason |
|---|---|
| `presentationFittingIdeal` | Keeps the minor ideal attached to one explicit finite free presentation as the lower computational datum. |
| `presentationFittingIdeal_eq_of_surjective` | Proves independence at the presentation layer before introducing the intrinsic module invariant. |
| `SurjectivePresentation` | Bundles exactly a finite coordinate source, a linear map, and surjectivity, without choosing a presentation from a finiteness proof. |
| `fittingIdeal` | Is the total, choice-free intrinsic ideal used by downstream module APIs. |
| `fittingIdealNegOne` | Represents the degree `-1` convention separately, avoiding integer indices in the ordinary family. |
| `precedingFittingIdeal` | Encodes the predecessor convention once so consumers do not unfold conditionals on the index. |
| `fittingIdeal_eq_presentationFittingIdeal` | Connects the intrinsic invariant to an explicit presentation for computation. |
| `fittingIdeal_eq_of_linearEquiv` | Makes invariance under module equivalence directly reusable without exposing a selected presentation. |

This source file declares no new API, instance, or notation.  It directly imports the canonical
owner and contains only checks, so it has no local proof unit or concrete-data audit.  Full data
and proof rationale is recorded in `ReasLib/RingTheory/FittingIdeal/PROOF_DEBT.md`.
