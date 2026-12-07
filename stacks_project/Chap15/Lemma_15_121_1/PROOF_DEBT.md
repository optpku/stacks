# API Rationale: Lemma 15.121.1

| Recalled API | Design reason |
|---|---|
| `Module.End.finiteLengthDeterminant_eq_mul_of_shortExact` | Determinant multiplicativity is stated for an endomorphism-compatible short exact sequence, the natural decomposition law for finite-length modules. |
| `Module.End.finiteLengthTrace_eq_add_of_shortExact` | Trace additivity is separate because its codomain operation and downstream arithmetic differ from determinant. |
| `Module.End.finiteLengthCharpoly_eq_mul_of_shortExact` | Characteristic-polynomial multiplicativity packages the strongest polynomial invariant of the compatible sequence. |
| `Module.End.toPolynomialModule` | An endomorphism is encoded as a polynomial-module structure, making stable submodules and composition factors available through standard module APIs. |
| `Module.End.StableCompositionSeries.factorMap` | The induced map on each stable composition factor is named data so invariants can be assembled factorwise. |
| `Module.End.finiteLengthDeterminant` | The determinant is defined intrinsically for finite-length modules and is independent of a chosen composition series. |
| `Module.End.finiteLengthTrace` | The trace is a separate intrinsic invariant with its own additive exact-sequence law. |
| `Module.End.finiteLengthCharpoly` | The characteristic polynomial retains the complete factorwise polynomial data and specializes to determinant and trace coefficients. |

Polynomial-module and stable-series data support the construction, but the three public invariants
are choice-independent.  Their exact-sequence laws remain separate so callers do not unpack a
single oversized invariant theorem.
