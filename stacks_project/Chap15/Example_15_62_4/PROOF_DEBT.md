# Example 15.62.4 integration

This facade recalls the two bounded-above derived-tensor spectral sequences and has no local proof
debt.

| Recalled API | Design reason |
|---|---|
| `TensorSpectralSequence.existsRightCohomology` | This proposition owns the filtration that first takes cohomology of the right factor without selecting spectral-sequence data globally. |
| `TensorSpectralSequence.existsLeftCohomology` | The symmetric filtration is separate because its page formula and indexing are not definitionally the same as the right-first construction. |
| `TensorSpectralSequence.pageTwoDifferential` | A named page datum records the source bidegree convention and prevents downstream sign/index reconstruction. |
| `TensorSpectralSequence.existsPair` | Joint existence supports comparisons while deliberately avoiding a noncanonical identification of the two filtrations. |
| `TensorSpectralSequence.IsRightCohomology` | The right-first page and convergence behavior are bundled as a reusable contract independent of construction witnesses. |
| `TensorSpectralSequence.IsLeftCohomology` | The matching left-first contract lets callers request only the orientation they use. |

Detailed witness and convergence design remains in the owner debt file.
