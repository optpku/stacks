# Lemma 15.14.6 API rationale

This chapter file is a tagged recall of
`ReasLib/RingTheory/AbsolutelyIntegrallyClosed/FreeExtension.lean`; it has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `IsAbsolutelyIntegrallyClosed.exists_freeExtension` | Keeps the source construction existential: it supplies an injective, free, ind-finite-free absolutely integrally closed extension without globally selecting one for every ring. |
| `RingHom.FiniteFree` | Names the map-level conjunction of finiteness and freeness, so the condition composes with ring-homomorphism towers rather than depending on a chosen algebra presentation. |
| `RingHom.finiteFree_algebraMap` | Bridges the map predicate to the canonical algebra-map instance, avoiding repeated coercion and typeclass plumbing in module-facing applications. |
| `RingHom.IndFiniteFree` | Exposes the semantic filtered-colimit property as the stable public predicate used by the extension theorem. |
| `RingHom.IndFiniteFree.Raw` | Packages explicit finite-free stages and transition data for constructors, while keeping those presentation choices out of the semantic predicate's consumer API. |
| `RingHom.IndFiniteFree.ofRaw` | Converts a verified raw presentation into the semantic property, centralizing the colimit proof instead of repeating it at each construction. |
| `RingHom.IndFiniteFree.ofFiniteFree` | Supplies the finite-free base case, showing a single finite-free map is already ind-finite-free without manufacturing a custom constant system downstream. |

The split between `Raw` data and `IndFiniteFree` property is deliberate: construction witnesses
remain explicit and auditable, while theorem statements depend only on the invariant property.
