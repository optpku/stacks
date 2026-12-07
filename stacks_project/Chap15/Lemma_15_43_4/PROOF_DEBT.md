# Lemma 15.43.4 API rationale

This file recalls the regular-local criterion for maximal-ideal completion and has no independent
proof units.

## API design reasons

| Checked interface | Reason for exposing it |
| --- | --- |
| `isRegularLocalRing_iff_isRegularLocalRing_maximalIdeal_adicCompletion A` | Fixes the carrier and maximal ideal in a typed source view while leaving all ring properties canonical instances. |

The biconditional avoids separate preservation/reflection aliases and introduces no local
presentation of either ring.
