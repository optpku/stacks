# Lemma 15.44.1 API rationale

This file recalls the Noetherianity equivalence at a prime of an etale algebra and has no
independent proof units.

## API design reasons

| Checked interface | Reason for exposing it |
| --- | --- |
| `Algebra.Etale.localizationAtPrime_isNoetherianRing_iff q` | Takes only the target spectrum point; its contraction canonically determines the source localization and avoids a redundant lies-over witness. |

The typed source view introduces no chosen localization equivalence.
