# API Rationale: Lemma 15.121.2

| Recalled API | Design reason |
|---|---|
| `Module.End.finiteLengthDeterminant_algebraLsmul_eq_norm_pow_length` | Scalar multiplication has determinant equal to the residue norm raised to module length, directly connecting local algebra and the finite-length invariant. |
| `IsLocalRing.isFiniteLength_restrictScalars` | Finite length survives restriction of scalars along the local map, supplying the exact instance required by the norm formula. |
| `Module.End.finiteLengthDeterminant` | The formula is stated for the shared intrinsic determinant rather than a separate scalar-multiplication construction. |

Restriction of scalars is the finiteness bridge; the norm-power identity is the arithmetic theorem.
Keeping them distinct makes the length and local-map assumptions visible at the correct layer.
