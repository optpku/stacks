# Lemma 15.41.4 API rationale

This file recalls composition of regular maps and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `RingHom.Regular.comp_of_noetherianFibers` | Owns the general composition theorem with the composite-fiber Noetherianity family explicit, avoiding a globally installed dependent instance. |
| `RingHom.Regular.comp` | Supplies the ergonomic specialization where target Noetherianity canonically discharges all fiber assumptions. |
| `RingHom.Regular.isRegularRing` | Exposes ascent of ring regularity as a direct consequence on the target, separate from constructing another composite map. |

The general theorem and Noetherian specialization are distinct so callers pay only for the
assumptions their setting needs.
