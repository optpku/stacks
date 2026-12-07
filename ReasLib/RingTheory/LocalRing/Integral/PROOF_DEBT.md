# Proof debt: maximal ideals in integral local algebras

This leaf owns the canonical contraction and lying-over facts for maximal
ideals of an integral algebra over a local ring.  Both declarations are
Prop-valued; the `LiesOver` instance is determined by the contraction equality
and introduces no noncanonical data.

## Proof-unit manifest

| Declaration | Role | Proof status |
| --- | --- | --- |
| `Ideal.IsMaximal.under_eq_maximalIdeal` | Identifies the contraction of a maximal ideal with the unique maximal ideal of the local base. | `:= sorry` |
| `Ideal.IsMaximal.instLiesOverMaximalIdeal` | Registers the resulting canonical lying-over fact for typeclass search. | `:= sorry` Prop instance |

## Owner files

| Declaration | Owner file |
| --- | --- |
| `Ideal.IsMaximal.under_eq_maximalIdeal` | `ReasLib/RingTheory/LocalRing/Integral.lean` |
| `Ideal.IsMaximal.instLiesOverMaximalIdeal` | `ReasLib/RingTheory/LocalRing/Integral.lean` |
