# Proof debt: finite DVR extensions

This leaf specializes the valuation-extension inequalities to discrete
valuation rings and exposes the small value-group bridges used by height-one
localization arguments.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `IsExtensionOfDiscreteValuationRings.finiteDimensional_residueField_of_finiteDimensional_fractionField_extension` | Canonical residue-field finite-dimensional instance derived from the finite fraction-field extension.  It is an instance because both residue fields and their algebra map are determined by the DVR extension. | `:= sorry` Prop instance |
| `IsExtensionOfDiscreteValuationRings.valuationRing_ramificationIndex_le` | Comparison between the DVR natural-number index and the valuation-ring `ℕ∞` index, isolated for reuse in the `e * f` inequality. | `:= sorry` |
| `IsExtensionOfDiscreteValuationRings.ramificationIndex_mul_residueDegree_le_finrank_of_finiteDimensional_fractionField_extension` | Source-facing finite-extension inequality (tag `09E5`); finiteness is required only here and on the residue-field instance. | `:= sorry` |
| `exists_source_value_group_unit_of_mem_valueGroup` | Genuine preimage existence for a value-group unit; it does not select a global section of the value-group map. | `:= sorry` existential Prop |
| `target_ring_unit_of_valuation_eq_one` | Genuine unit-lifting existence statement for a valuation-one fraction-field element. | `:= sorry` existential Prop |

The local `FractionRing.liftAlgebra` and scalar-tower instances are intentional
definitional-equality pins used only while comparing the two canonical
fraction fields.  They are not part of the public declaration parameters.

## Proof-unit manifest

| Declaration | Owner file |
| --- | --- |
| `IsExtensionOfDiscreteValuationRings.finiteDimensional_residueField_of_finiteDimensional_fractionField_extension` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/Finite.lean` |
| `IsExtensionOfDiscreteValuationRings.valuationRing_ramificationIndex_le` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/Finite.lean` |
| `IsExtensionOfDiscreteValuationRings.ramificationIndex_mul_residueDegree_le_finrank_of_finiteDimensional_fractionField_extension` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/Finite.lean` |
| `exists_source_value_group_unit_of_mem_valueGroup` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/Finite.lean` |
| `target_ring_unit_of_valuation_eq_one` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/Finite.lean` |
