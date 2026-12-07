# Proof debt: quotient-group actions on fixed subalgebras

This manifest covers `ReasLib/RingTheory/Invariant/FixedPoints/QuotientGroup.lean` for Stacks tag
`0BU6`.

## Concrete data audit

`FixedPoints.quotientAction` is Mathlib's explicit
`IsGaloisGroup.mulSemiringActionQuotient`, instantiated through the canonical subgroup action.  It
does not choose quotient representatives.  Any inherited `sorryAx` is confined to the
proposition-valued `IsGaloisGroup` bridge, not to an unspecified action map.

## Proof-unit manifest

| Declaration | Canonical route | Proof status |
| --- | --- | --- |
| `FixedPoints.subgroupOfIsGaloisGroup` | Transport the canonical subgroup Galois action along `H.subgroupOf H' ≃ H`. | `:= sorry` |
| `FixedPoints.algebraMap_quotientAction_mk` | Quotient-action computation on representatives. | `:= sorry` |
| `FixedPoints.quotientIsInvariant` | Fixed elements of `H' / H` are exactly the `H'`-fixed elements. | `:= sorry` |
| `FixedPoints.quotientAction_smul_under_of_le_stabilizer` | Quotient induction and stability of the ambient ideal. | `:= sorry` |
| `FixedPoints.under_isStable_quotientAction_of_le_stabilizer` | Pointwise application of the contraction formula. | `:= sorry` |
| `FixedPoints.quotientIsGaloisGroup` | The finite Galois quotient theorem and `quotientIsInvariant`. | `:= sorry` |
