# Lemma 15.23.20 API rationale

This file is a tagged recall of reflexivity of finite integral closures and has no independent
proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `integralClosure.instIsReflexiveOfFinite` | Is an instance because the integral closure, scalar tower, extension field, and module finiteness canonically determine the reflexivity property. |

The owner keeps the fraction-field algebra and scalar tower in the typeclass context rather than
selecting comparison equivalences in a theorem statement.
