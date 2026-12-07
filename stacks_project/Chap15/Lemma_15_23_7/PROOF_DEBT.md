# Lemma 15.23.7 API rationale

This file is a tagged recall of reflexivity under flat base change and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Module.IsReflexive.baseChange_of_flat` | Uses the canonical scalar-first tensor product and keeps flatness plus domain structures as instances, with independent universes and no chosen base-change equivalence. |

The result is attached to the reflexivity property namespace and selects no presentation of the
base-changed module.
