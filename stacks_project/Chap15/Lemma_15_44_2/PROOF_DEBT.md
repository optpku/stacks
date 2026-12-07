# Lemma 15.44.2 API rationale

This file recalls etale-local Krull-dimension invariance and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Algebra.Etale.ringKrullDim_localizationAtPrime_eq` | Uses the target prime and its canonical contraction to state local dimension equality without an unnecessary global Noetherian assumption. |

The theorem remains numerical and selects no chain of primes or spectrum homeomorphism.
