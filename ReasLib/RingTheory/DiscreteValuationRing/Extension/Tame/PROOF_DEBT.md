# Proof debt: tame DVR field extensions

This leaf owns tower descent/composition and the canonical normal-closure, Galois-overfield, and
common-overfield API for finite separable tame extensions of a DVR fraction field.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `DVR.Field.IsTamelyRamified.ofTower` | Descends residue separability and prime-to-characteristic ramification through a finite separable tower. | `:= sorry` proposition |
| `DVR.Field.IsTamelyRamified.ofTameOnIntegralClosureTower` | Composes the two branchwise components of tame ramification through the canonical integral-closure tower. | `:= sorry` proposition |
| `DVR.Field.IsTamelyRamified.normalClosure` | Records that the canonical normal closure is the concrete tame witness used by the Galois-overfield construction. | `:= sorry` proposition |
| `DVR.Field.IsTamelyRamified.existsGaloisExtension` | Genuine source existence statement for a finite Galois tame overfield; no global witness is selected. | `:= sorry` existential proposition |
| `DVR.Field.IsTamelyRamified.existsCommonExtension` | Genuine source existence statement for a common finite separable tame overfield. | `:= sorry` existential proposition |

`DVR.Field.IsTamelyRamified.IsTamelyRamifiedOnTower` is an explicit proposition definition and
has no proof debt.  It quantifies over all branches instead of choosing a product decomposition.

## Proof-unit manifest

| Declaration | Owner file |
| --- | --- |
| `DVR.Field.IsTamelyRamified.ofTower` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/Tame.lean` |
| `DVR.Field.IsTamelyRamified.ofTameOnIntegralClosureTower` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/Tame.lean` |
| `DVR.Field.IsTamelyRamified.normalClosure` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/Tame.lean` |
| `DVR.Field.IsTamelyRamified.existsGaloisExtension` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/Tame.lean` |
| `DVR.Field.IsTamelyRamified.existsCommonExtension` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/Tame.lean` |

## Data audit

The only new definition is proposition-valued.  The normal closure is the explicit Mathlib
`IntermediateField.normalClosure`; the two noncanonical overfield statements remain existential and
do not install chosen field/algebra structures globally.
