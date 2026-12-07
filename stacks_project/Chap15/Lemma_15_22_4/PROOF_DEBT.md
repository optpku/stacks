# Lemma 15.22.4 API rationale

This file is a tagged recall of torsion-free flat base change and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `inferInstance : Module.IsTorsionFree R' (R' tensor[R] M)` | Checks the source statement in the canonical scalar-first tensor orientation and confirms ordinary instance inference needs no local adapter. |
| `Module.IsTorsionFree.baseChange_of_flat` | Exposes the named construction theorem for explicit proof composition and documents the flat/domain assumptions underlying the instance. |

The inferred view and named theorem share one owner. No finite, Noetherian, or chosen tensor
equivalence hypothesis is added.
