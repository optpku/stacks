# API Rationale: Equation 15.72.1.1

| Recalled API | Design reason |
|---|---|
| `TensorProduct.lift.equiv` | The degreewise statement is ordinary tensor-Hom currying; using the Mathlib equivalence keeps it independent of complex-level totalization choices. |

The chapter specializes the canonical equivalence to three terms and introduces no wrapper API.
