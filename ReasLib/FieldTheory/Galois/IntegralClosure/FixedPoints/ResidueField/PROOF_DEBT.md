# Proof debt: residue fields of Galois integral-closure fixed subalgebras

This manifest covers
`ReasLib/FieldTheory/Galois/IntegralClosure/FixedPoints/ResidueField.lean` for Stacks tag `0BU6`.

## Concrete data audit

`integralClosure.FixedPoints.ResidueField.algebraOfBase` is the named residue algebra for the
canonical base/fixed-subalgebra contraction pair.  It delegates to
`Ideal.ResidueField.algebraOfLiesOver` and is deliberately not registered globally.

## Proof-unit manifest

| Declaration | Canonical route | Proof status |
| --- | --- | --- |
| `integralClosure.FixedPoints.ResidueField.under_liesOver_maximalIdeal` | Contraction transitivity and the integral-closure branch contraction theorem. | `:= sorry` |
| `integralClosure.FixedPoints.ResidueField.baseMap_bijective` | The decomposition fixed-field residue theorem and the canonical lying-over residue map. | `:= sorry` |
