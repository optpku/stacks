# Lemma 15.23.15 API rationale

This file is a tagged recall of the local characterization of reflexive modules and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Module.IsReflexive.iff_forall_localization_or_depth_ge_two` | States the reflexive-or-depth alternative directly at each prime and hides the associated-prime injectivity machinery used internally. |

The theorem uses `LocalizedModule.AtPrime`, so no local model or comparison equivalence is selected
by callers.
