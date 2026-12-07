# Lemma 15.23.8 API rationale

This file is a tagged recall of reflexivity for linear-map modules and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Module.IsReflexive.linearMap_of_finitePresentation` | Assumes finite presentation of the source of `Hom`, the actual algebraic input, rather than baking the source's stronger Noetherian finite-module specialization into the owner. |

The canonical linear-map module structure is reused; no dual basis or evaluation equivalence is
chosen in the statement.
