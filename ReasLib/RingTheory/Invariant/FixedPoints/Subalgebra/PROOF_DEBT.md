# Proof debt: inclusions between fixed subalgebras

This manifest covers `ReasLib/RingTheory/Invariant/FixedPoints/Subalgebra.lean` for Stacks tag
`0BU6`.

## Concrete data audit

`FixedPoints.subalgebraAlgebraOfLe` is the explicit algebra structure induced by the canonical
fixed-subalgebra inclusion.  It contains no chosen inverse or carrier element.  Its associated
scalar-tower and lying-over declarations are proposition-valued compatibility facts.

## Proof-unit manifest

| Declaration | Canonical route | Proof status |
| --- | --- | --- |
| `FixedPoints.subalgebra_le_of_le` | Contravariance of fixed points under subgroup inclusion. | `:= sorry` |
| `FixedPoints.algebraMap_subalgebraAlgebraOfLe` | Unfold the named `RingHom.toAlgebra` inclusion. | `:= sorry` |
| `FixedPoints.under_liesOver_under_of_le` | Transitivity of contraction along canonical inclusions. | `:= sorry` |
| `FixedPoints.subalgebra_isScalarTower_of_le` | Algebra-map compatibility of nested subtype inclusions. | `:= sorry` |
| `FixedPoints.subalgebra_isScalarTower_of_le_of_le` | The same compatibility for a three-subgroup chain. | `:= sorry` |
| `FixedPoints.subalgebra_isIntegral` | Finite orbit polynomials over the fixed subalgebra. | `:= sorry` |
