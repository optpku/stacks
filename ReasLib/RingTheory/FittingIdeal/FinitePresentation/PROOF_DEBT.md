# Proof Debt: finite generation of Fitting ideals

This leaf extracts Lemma 15.8.4 (5), tag `07ZA`, from
`stacks_project/Chap15/Lemma_15_8_4.lean`. It depends only on finite
presentations and the intrinsic Fitting ideal owner, with no chapter import.

## API rationale

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `Module.FinitePresentation.fittingIdeal_fg` | 5/5 | Finite generation is derived specifically from a finite presentation, so the proposition namespace absorbs the hypothesis and supports dot-style discovery. The index `k` stays explicit because every Fitting ideal is covered. The statement uses the intrinsic `fittingIdeal` owner rather than exposing a chosen presentation matrix. |

`Module.FinitePresentation R M` remains a typeclass input because it is a
canonical module property reused by instance search. The ring and module are
implicit and no presentation witnesses or local instances appear on the public
surface.

## Proof-unit manifest

| Declaration | File | Body | Reason for deferral |
| --- | --- | --- | --- |
| `Module.FinitePresentation.fittingIdeal_fg` | `ReasLib/RingTheory/FittingIdeal/FinitePresentation.lean` | `:= sorry` | choose a finite free presentation and identify the ideal with a finite span of minors |

The declaration is proposition-valued; this leaf introduces no concrete data.
