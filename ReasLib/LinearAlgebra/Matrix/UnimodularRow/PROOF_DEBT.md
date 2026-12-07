# Proof debt: unimodular rows

This manifest tracks the proposition-level criteria and existence results
deferred in `ReasLib.LinearAlgebra.Matrix.UnimodularRow`.

| Declaration | Proof route | Status |
|---|---|---|
| `Matrix.IsUnimodularRow.iff_surjective_linearCombination` | Identify the linear-combination range with the ideal spanned by the row entries. | `:= sorry` |
| `Matrix.IsUnimodularRow.of_generalLinearGroup` | Pair a matrix row with the corresponding inverse column to obtain a linear combination equal to one. | `:= sorry` |
| `Matrix.IsUnimodularRow.exists_generalLinearGroup` | Induct on row length, normalize the initial entries by Bezout operations, and attach a padded endpoint `2 × 2` completion. | `:= sorry` |
| `Matrix.IsUnimodularRow.exists_generalLinearGroup_of_surjective` | Convert surjectivity to unimodularity and invoke the completion theorem. | `:= sorry` |

Data audit: `Matrix.IsUnimodularRow` is an explicit `Prop` definition.
General-linear completions are noncanonical source witnesses and remain under
an existential quantifier; no completion matrix is selected globally.
