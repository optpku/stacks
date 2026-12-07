# API Rationale: Lemma 15.128.2

| Recalled API | Design reason |
|---|---|
| `Module.ClosedFiber.shortExact` | The visible quotient and hidden subspace are organized as a canonical short exact sequence in the closed fiber. |
| `Module.ClosedFiber.visibleClass` | A section's visible class is named data in the quotient relevant to local splitting. |
| `Module.ClosedFiber.visibleLinearForm_surjective` | Surjectivity of the visible linear form states that every visible value can be realized by a fiber class. |
| `Module.ClosedFiber.selectedSectionsSplitAfterInverting_iff_linearIndependent` | Selected sections split after localization exactly when their visible fiber classes are linearly independent. |

The short exact sequence explains the quotient; visible classes and linear forms are computational
views; the iff is the local splitting criterion.  Linear independence avoids choosing a complement
or basis.
