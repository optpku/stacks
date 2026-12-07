# Lemma 15.20.3 API rationale

This file is a tagged recall of the finite-type closed-fiber base-change criterion and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Ideal.IsClosedFiberFlatQuotient.baseChange_iff_map_eq_bot_of_finiteType` | Gives the alternative proof route using finite type instead of target Noetherianity, keeping its genuinely different minimal assumptions visible. |
| `Ideal.IsClosedFiberFlatQuotient` | Recalls the common predicate separately so the two base-change criteria share one semantic owner. |

The finite-type and Noetherian theorems remain separate rather than taking a disjunction or
optional parameter, which keeps elaboration and assumption discovery predictable.
