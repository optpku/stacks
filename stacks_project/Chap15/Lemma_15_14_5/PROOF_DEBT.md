# Lemma 15.14.5 API rationale

This file recalls the fraction-ring characterization of absolute integral closedness and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `IsAbsolutelyIntegrallyClosed.iff_isAlgClosed_fractionRing` | Provides the ergonomic criterion for Mathlib's canonical fraction ring, which is the model used by most domain arguments. |
| `IsAbsolutelyIntegrallyClosed.iff_isAlgClosed_of_isFractionRing` | Generalizes the same criterion to any chosen fraction-field model, preventing downstream proofs from transporting through a particular implementation. |

The canonical specialization and model-independent theorem share one mathematical owner but have
different elaboration roles; neither selects an algebraic closure.
