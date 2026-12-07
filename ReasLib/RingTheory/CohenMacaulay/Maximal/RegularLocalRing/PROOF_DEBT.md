# Proof debt: maximal Cohen--Macaulay modules over regular local rings

This leaf exposes the depth computation and its freeness consequence without
choosing a resolution, regular system of parameters, or module basis.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `Module.MaximalCohenMacaulay.moduleDepth_eq_spanFinrank_maximalIdeal` | Numerical depth identification used as the homological intermediate statement. | `:= sorry` |
| `Module.MaximalCohenMacaulay.free_of_isRegularLocalRing` | Canonical freeness consequence (tag `00NT`) returned as a Prop class rather than a selected basis. | `:= sorry` |

`IsRegularLocalRing R` supplies the required local and Noetherian structure;
the API does not duplicate those assumptions or require a finite-module
parameter beyond what `MaximalCohenMacaulay` already owns.

## Proof-unit manifest

1. `Module.MaximalCohenMacaulay.moduleDepth_eq_spanFinrank_maximalIdeal` --
   `ReasLib/RingTheory/CohenMacaulay/Maximal/RegularLocalRing.lean`.
2. `Module.MaximalCohenMacaulay.free_of_isRegularLocalRing` -- same file.
