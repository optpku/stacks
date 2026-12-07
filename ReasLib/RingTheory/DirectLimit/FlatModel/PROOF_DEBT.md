# Proof debt: flat models at directed stages

This leaf packages the source-system form of the finite-presentation descent
statement.  It returns the stage, algebra, module, comparison map, and
`RingHom.FlatModel` as a genuine existential result rather than choosing any of
them globally.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `Ring.DirectLimit.FlatModel.exists_atStage` | Source-faithful stage-existence theorem (tag `02JO`).  The chosen colimit equivalence is an explicit input, so the stage map uses `Ring.DirectLimit.toLimitHom`; the returned `RingHom.FlatModel` centralizes the square and base-change laws. | `:= sorry` existential Prop |

The universes of the stage rings, stage algebras, stage modules, and final
module are independent.  The local `let r` is a dependent abbreviation for
the selected stage map, not an ambient instance.  `P.finitePresentation` is a
proof-valued field condition in the existential conclusion, not hidden
computational data.

## Proof-unit manifest

1. `Ring.DirectLimit.FlatModel.exists_atStage` --
   `ReasLib/RingTheory/DirectLimit/FlatModel.lean` -- construct the finite
   presentation model and its flat comparison square at some directed stage.
