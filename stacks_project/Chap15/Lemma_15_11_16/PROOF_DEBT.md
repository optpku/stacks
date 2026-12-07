# Lemma 15.11.16 API rationale

This file is a tagged recall of `ReasLib/RingTheory/Henselian/ZeroLocus/Connected.lean` and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `PrimeSpectrum.connectedSpace_zeroLocus_prime_add_of_henselianRing` | Names the geometric consequence in `PrimeSpectrum`, with the prime and Henselian ideal explicit and the closed subset represented by the canonical `zeroLocus` of their sum. |

The theorem returns the standard `ConnectedSpace` proposition, so it composes with topology APIs
without introducing a custom connectedness predicate or a chosen component.
