# Proof debt: formal smoothness after finite DVR base change

This leaf owns one branchwise proposition.  All tensor, normalization, and localization maps are
imported canonical data rather than reconstructed in the theorem statement.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `DVR.Field.BaseChange.formallySmoothAt` | Source-faithful stability of maximal-adic formal smoothness on a selected branch after finite fraction-field base change.  The branch ideals and `LiesOver` relation stay explicit because they are mathematical inputs, not canonical instances selected by the owner. | `:= sorry` proposition |

## Proof-unit manifest

1. `DVR.Field.BaseChange.formallySmoothAt` --
   `ReasLib/RingTheory/DiscreteValuationRing/Extension/BaseChange/FormalSmooth.lean` -- apply adic
   formal-smoothness base change, compare the reduced tensor normalization through
   `integralClosure.BaseChange.tensorMap`, localize at the chosen branches, and transport the target
   maximal ideal through the branch equivalence.

## Data audit

The theorem is proposition-valued.  The local homomorphism in its conclusion is the explicit
Mathlib `Localization.localRingHom`; no branch, localization map, or equivalence is selected by a
new public datum.
