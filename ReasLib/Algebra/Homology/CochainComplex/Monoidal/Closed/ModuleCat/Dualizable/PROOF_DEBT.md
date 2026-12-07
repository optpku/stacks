# Proof Debt: Dualizability Criterion for Module Complexes

| API | Reuse | Design reason |
|---|---:|---|
| `IsBoundedFiniteProjective.of_bounded` | 5/5 | Converts an explicit boundedness witness and termwise finite-projective facts into the canonical bundled predicate. |
| `IsBoundedFiniteProjective.isIso_tensorIhomUnitToEnd` | 5/5 | Activates the generic tensor-to-endomorphism criterion with the module-specific bounded finite-projective hypothesis. |
| `IsBoundedFiniteProjective.isRightDualizable` | 5/5 | Exposes the categorical dualizability consequence as a proposition, leaving the generic dual object canonical. |
| `IsBoundedFiniteProjective.exactPairing` | 5/5 | Returns the canonical exact pairing supplied by the generic duality owner when the predicate is an instance. |
| `IsBoundedFiniteProjective.exactPairingOf` | 5/5 | Explicit-witness adapter that avoids installing a temporary instance in source proofs. |

`exactPairing` and `exactPairingOf` are explicit constructions from the generic owner; the other
three declarations are propositions or `IsIso`/dualizability classes.  The only proof units are
`of_bounded`, `isIso_tensorIhomUnitToEnd`, and `isRightDualizable`; no data is selected by `sorry`.
