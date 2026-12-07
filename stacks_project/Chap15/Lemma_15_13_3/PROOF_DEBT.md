# Lemma 15.13.3 API rationale

This file directly recalls the smooth-lifting owner
`ReasLib/RingTheory/Smooth/Henselian.lean`; it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Algebra.Smooth.exists_lift_of_henselian` | Locates the theorem in the established smoothness namespace and returns an existential compatible algebra homomorphism, since a smooth lift is generally nonunique. |

The compatibility equation remains part of the conclusion, so callers retain the precise source
map while the facade selects no lift data.
