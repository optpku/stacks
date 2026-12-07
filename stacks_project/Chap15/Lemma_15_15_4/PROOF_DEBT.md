# Lemma 15.15.4 API rationale

This chapter file is a tagged recall of the reusable universally-injective TFAE and its base
predicate; it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `LinearMap.UniversallyInjective.properFGIdealAnnihilator_tfae` | Keeps the five source criteria in one canonical `List.TFAE`, while each clause uses existing annihilator, projective, complemented, and split-map predicates. |
| `LinearMap.UniversallyInjective` | Recalls the foundational map property separately so callers can state individual clauses without depending on the bundled five-way theorem. |

The exact TFAE belongs with the reusable property rather than in the chapter. It introduces no
chosen scalar extension, cokernel, complement, or splitting data.
