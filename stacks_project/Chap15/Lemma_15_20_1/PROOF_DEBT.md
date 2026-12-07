# Lemma 15.20.1 API rationale

This file is a tagged recall of the closed-fiber flat-quotient owner and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Ideal.IsClosedFiberFlatQuotient.exists_isLeast` | Returns the least ideal existentially, avoiding a global choice; completeness, Noetherianity, and module finiteness occur only on this existence result. |
| `Ideal.IsClosedFiberFlatQuotient` | Names the ideal-indexed predicate at generic assumptions, with containment in the maximal ideal explicit and the canonical quotient flatness locus reused. |

Separating predicate from existence keeps the core reusable and prevents stronger local-ring
hypotheses from entering every statement.
