# Proof debt: unramified DVR field extensions

This leaf owns the tower, normal-closure, common-overfield, and
integral-closure-tower closure API for finite separable unramified field
extensions of the fraction field of a discrete valuation ring.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `DVR.Field.IsUnramified.ofTower` | Descends the branchwise residue-field and ramification-index conditions through a finite separable tower. | `:= sorry` |
| `DVR.Field.IsUnramified.normalClosure` | Records that the canonical normal closure is the concrete unramified witness used by the Galois-overfield construction. | `:= sorry` |
| `DVR.Field.IsUnramified.existsGaloisExtension` | Genuine source existence statement for a finite Galois unramified overfield; no global witness is selected. | `:= sorry` existential Prop |
| `DVR.Field.IsUnramified.existsCommonExtension` | Genuine source existence statement for a common finite separable unramified overfield. | `:= sorry` existential Prop |
| `DVR.Field.IsUnramified.atIntegralClosureTower` | Composes the two local branchwise unramifiedness hypotheses through the integral-closure tower. | `:= sorry` |
| `DVR.Field.IsUnramified.ofIntegralClosureTower` | Packages branchwise composition back into the canonical field-extension predicate. | `:= sorry` |

`DVR.Field.IsUnramified.IsUnramifiedOnTower` is explicit Prop-valued data and
has no proof debt.  Its internal `letI` pins the canonical algebra structure
`integralClosure A L -> integralClosure A M` used by the branch predicate.

## Proof-unit manifest

| Declaration | Owner file |
| --- | --- |
| `DVR.Field.IsUnramified.ofTower` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/Unramified.lean` |
| `DVR.Field.IsUnramified.normalClosure` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/Unramified.lean` |
| `DVR.Field.IsUnramified.existsGaloisExtension` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/Unramified.lean` |
| `DVR.Field.IsUnramified.existsCommonExtension` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/Unramified.lean` |
| `DVR.Field.IsUnramified.atIntegralClosureTower` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/Unramified.lean` |
| `DVR.Field.IsUnramified.ofIntegralClosureTower` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/Unramified.lean` |
