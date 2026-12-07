# Lemma 15.20.2 API rationale

This file is a tagged recall of the Noetherian closed-fiber base-change criterion and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Ideal.IsClosedFiberFlatQuotient.baseChange_iff_map_eq_bot_of_noetherian` | Accepts leastness explicitly and states both directions in one `iff`; target Noetherianity is confined to the route that needs it. |
| `Ideal.IsClosedFiberFlatQuotient` | Recalls the underlying predicate independently so callers can formulate hypotheses without importing the stronger theorem assumptions. |

Locality and the local-hom condition remain canonical instances. No selected least ideal is hidden
inside the theorem.
