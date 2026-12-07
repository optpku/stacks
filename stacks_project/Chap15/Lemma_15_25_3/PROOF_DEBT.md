# Lemma 15.25.3 API rationale

This file is a tagged recall of weighted-graded finite-presentation descent and has no independent
proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Module.FinitePresentation.ofWeightedGradedFlat` | Keeps positive weights and the grading family explicit while using canonical decomposition and graded-smul instances; `[Finite sigma]` avoids selecting a `Fintype`. |

Flatness is required only over the local base ring. The theorem introduces no basis, enumeration,
or stronger Noetherian assumption.
