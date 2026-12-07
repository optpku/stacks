# Definition 15.14.1 API rationale

This file is a tagged recall of the canonical absolutely-integrally-closed interface and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `IsAbsolutelyIntegrallyClosed` | Uses one typeclass predicate for the ring property, allowing quotient, localization, and Henselian consequences to share standard instance search. |
| `IsAbsolutelyIntegrallyClosed.splits` | Exposes the defining polynomial-splitting operation as a method on the predicate, so callers can obtain roots or factorizations without unfolding its implementation. |

The class is Prop-valued and selects no roots globally; each use of `splits` retains its polynomial
input and the resulting existential data locally.
