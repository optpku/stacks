# Lemma 15.43.8 API rationale

This file recalls flatness reflection for the canonical local completion map and has no independent
proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `AdicCompletion.mapLocal_flat_iff` | Gives the symmetric flatness criterion on the already constructed completion map, with no duplicate algebra structure. |
| `AdicCompletion.mapLocal` | Exposes the inverse-limit map as concrete data assembled from finite quotient maps, independently of any flatness proof. |
| `AdicCompletion.mapLocal_comp` | Provides the bundled extension formula that characterizes the map and should be used instead of unfolding its inverse-limit construction. |

The map's axiom audit is independent of the Prop-valued equivalence. The facade registers no
global alternative Algebra view.
