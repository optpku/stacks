# Lemma 15.8.4 API

The nine source clauses remain separate owner theorems because their assumptions and downstream
uses differ.

| Clause/API | Design reason |
|---|---|
| `FittingIdeal.eq_top_of_surjective` | Turns an explicit generator bound into the unit ideal without choosing a presentation. |
| `FittingIdeal.directSum_zero` | Gives the common zeroth-degree product formula in its simplest rewrite orientation. |
| `FittingIdeal.directSum` | Retains the full convolution formula for arbitrary degree. |
| `fittingIdeal_baseChange` | States compatibility with scalar extension on the intrinsic invariant rather than presentation matrices. |
| `Module.FinitePresentation.fittingIdeal_fg` | Places finite generation in the hypothesis namespace and requires no stronger module property. |
| `FittingIdeal.mono_of_surjective` | Uses the module surjection as explicit evidence for the correct ideal inequality. |
| `FittingIdeal.zero_le_annihilator` | Connects the zeroth determinant invariant to the annihilator without claiming equality. |
| `Module.zeroLocus_fittingIdeal_zero_eq_support` | Identifies the canonical closed set with module support using only finite generation. |
| `FittingIdeal.quotientAtZero` | Supplies the quotient normalization used as the terminal concrete case. |

The chapter leaf is a direct recall and creates no declaration, instance, notation, or proof
unit.  Owner-level manifests live under `ReasLib/RingTheory/FittingIdeal`.
