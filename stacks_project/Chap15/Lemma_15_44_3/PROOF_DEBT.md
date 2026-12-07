# Lemma 15.44.3 API rationale

This file recalls regular-locality at etale prime localizations and has no independent proof units.

## API design reasons

| Checked interface | Reason for exposing it |
| --- | --- |
| `Algebra.Etale.localizationAtPrime_isRegularLocalRing_iff q` | Uses one target prime whose contraction determines the source point, yielding a direct biconditional with no separate lies-over or localization-model inputs. |

The statement is a typed source view of the reusable owner and adds no instances.
