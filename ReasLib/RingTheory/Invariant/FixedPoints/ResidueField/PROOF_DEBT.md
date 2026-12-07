# Proof debt: residue fields of nested fixed subalgebras

This manifest covers `ReasLib/RingTheory/Invariant/FixedPoints/ResidueField.lean` for Stacks tag
`0BU6`.

## Concrete data audit

`FixedPoints.ResidueField.algebraOfLe` is the named residue algebra associated to the canonical
fixed-subalgebra inclusion and its canonical contraction pair.  It is intentionally not a global
instance because the same residue-field carrier can occur in several subgroup towers.

## Proof-unit manifest

| Declaration | Canonical route | Proof status |
| --- | --- | --- |
| `FixedPoints.ResidueField.isScalarTower_of_le_of_le` | `Ideal.ResidueField.map_comp` for the three canonical fixed-subalgebra inclusions. | `:= sorry` |
