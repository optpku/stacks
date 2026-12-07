# Lemma 15.14.4 API rationale

This file recalls the descent theorem from
`ReasLib/RingTheory/AbsolutelyIntegrallyClosed/IntegrallyClosed.lean`; it has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `IsIntegrallyClosedIn.isAbsolutelyIntegrallyClosed (B := Localization M)` | Keeps the source localization-at-nonzerodivisors assumptions visible as a typed specialization, documenting that the canonical localization model satisfies the general descent interface. |
| `IsIntegrallyClosedIn.isAbsolutelyIntegrallyClosed` | Owns the reusable theorem at the weakest algebraic boundary: integral closedness of the base inside any absolutely integrally closed ambient algebra. |

The first `#check` is intentionally a view rather than a new declaration. It preserves source
traceability without forcing the general owner to mention localization or nonzerodivisors.
