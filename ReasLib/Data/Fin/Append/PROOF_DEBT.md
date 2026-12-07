# Proof Debt: Ranges of Appended Finite Families

## API design

| Declaration | Role and design reason | Assumption boundary |
| --- | --- | --- |
| `Set.range_fin_append` | States the invariant set-level result of appending two finite families. Owning the theorem in `Set` makes it usable by cover, span, and generation arguments without exposing the case split on `Fin m ⊕ Fin n`. | The element type is arbitrary and both family lengths may be zero; no decidable equality, nonemptiness, or finiteness instance beyond the explicit `Fin` indices is needed. |

The equality is oriented from the composite family to the union because that
is the rewriting direction used when a single finite family is split into two
blocks.

## Proof status

`Set.range_fin_append` has a complete proof in
`ReasLib/Data/Fin/Append.lean`. It splits the appended index using
`Fin.addCases` and uses `Fin.append_left` and `Fin.append_right` in both
directions. There is no remaining proof obligation for this theorem.
