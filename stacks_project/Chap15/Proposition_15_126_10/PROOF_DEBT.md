# API Rationale: Proposition 15.126.10

| Recalled API | Design reason |
|---|---|
| `IsNormalRing.ReducedPrincipalQuotient.exists_mem_radical` | For a reduced principal quotient of a normal ring, the proposition returns an element in the relevant radical satisfying the required divisor behavior. |

The witness is inherently noncanonical and remains existential.  The theorem is owned by the
normal-ring principal-quotient API rather than by this source proposition's local notation.
