# Lemma 15.14.3 API rationale

This chapter file recalls the quotient and localization closure API for absolutely integrally
closed rings; it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `IsAbsolutelyIntegrallyClosed.quotient` | Gives the quotient closure theorem in the property namespace, with the ideal explicit because different quotients are independent targets. |
| `IsAbsolutelyIntegrallyClosed.of_isLocalization` | States the model-independent transport theorem for any algebra satisfying `IsLocalization`, allowing noncanonical localization realizations to reuse the result. |
| `IsAbsolutelyIntegrallyClosed.localization` | Provides the canonical instance for Mathlib's selected `Localization M`, removing repetitive transport calls in ordinary use. |

The general theorem and canonical instance are both retained: one supports arbitrary models, while
the other is the unique inference-friendly specialization.
