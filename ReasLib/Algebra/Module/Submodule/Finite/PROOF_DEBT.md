# Finite submodule import-surface memory

## Integration decisions

| Surface | Action | Reason |
| --- | --- | --- |
| Former `Submodule.fg_of_finite` | `remove` | Its statement was exactly the proposition-level direction of `Module.Finite.iff_fg`; repository search found no downstream use requiring the wrapper name. |
| `Module.Finite.iff_fg` | `reuse_existing` | Mathlib owns the canonical equivalence between finiteness of a submodule carrier and `Submodule.FG`. |
| `Submodule.FG.of_finite` | `reuse_existing` | Mathlib also owns the typeclass-driven convenience projection for callers that already have a finite-module instance. |

## API design reasons

- The file remains as a stable, lightweight import surface, but it introduces no alias
  whose only purpose is changing an explicit proposition argument into a local theorem name.
- Callers with a term `h : Module.Finite R N` should use `Module.Finite.iff_fg.mp h`; callers with a
  canonical instance should use `Submodule.FG.of_finite`.  These two Mathlib interfaces already
  cover both inference modes.
- No local `letI` is needed to turn an explicit finiteness term into an instance merely to invoke
  `Submodule.FG.of_finite`; the proposition-level `iff` is the direct API.
- The Stacks `052N` tag association lives in the source-facing items under `stacks_project/`;
  published ReasLib leaves carry no `#check` commands.
- There are no new declarations, instances, notations, or proof units.  The two canonical owners
  are audited with `#print axioms` and have no `sorryAx`.
