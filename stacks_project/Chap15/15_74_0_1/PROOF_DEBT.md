# API Rationale: Equation 15.74.0.1

| Recalled API | Design reason |
|---|---|
| `DerivedTensor.Right.Closed.adjunction` | Owns the fixed-right derived tensor/internal-Hom adjunction, so the equation does not rebuild a chosen closed structure in the chapter. |
| `DerivedTensor.Right.Closed.homEquiv` | Provides the objectwise Hom equivalence in the orientation used by the source equation. |
| `DerivedTensor.Right.Closed.uncurryEquiv` | Provides the inverse orientation for consumers that need to pass from a morphism to its tensor representative. |

This file is a source-facing recall only: the adjunction and both equivalences remain canonical data
in `ReasLib`, and no chapter-local instance or proof body is introduced.
