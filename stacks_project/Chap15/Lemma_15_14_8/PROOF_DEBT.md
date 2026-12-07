# Lemma 15.14.8 API rationale

This chapter file recalls the idempotent criteria from
`ReasLib/RingTheory/Henselian/AbsolutelyIntegrallyClosed.lean`; it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `henselianRing_iff_le_jacobson_and_bijective_on_idempotents` | Preserves the exact source criterion, naming the canonical quotient idempotent map and separating Jacobson containment explicitly. |
| `henselianRing_iff_le_jacobson_and_surjective_on_idempotents` | Exposes the fine-grained simplification in which injectivity follows from Jacobson containment, so lifting arguments need prove only surjectivity. |

Both APIs are Prop equivalences about one canonical map. They introduce no quotient representatives,
inverse functions, aliases, notation, or instances.
