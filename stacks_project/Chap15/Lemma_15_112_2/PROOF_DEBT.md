# API Rationale: Lemma 15.112.2

| Recalled API | Design reason |
|---|---|
| `IsExtensionOfDiscreteValuationRings.finiteDimensional_residueField_of_finiteDimensional_fractionField_extension` | Finite field degree implies finite residue degree as an atomic structural consequence. |
| `IsExtensionOfDiscreteValuationRings.ramificationIndex_mul_residueDegree_le_finrank_of_finiteDimensional_fractionField_extension` | The `e*f` inequality relates local invariants to the ambient fraction-field degree. |
| `IsExtensionOfDiscreteValuationRings.ramificationIndex` | The canonical ramification invariant remains directly reusable. |
| `IsExtensionOfDiscreteValuationRings.residueDegree` | The canonical residue invariant remains directly reusable. |
| `IsExtensionOfDiscreteValuationRings.residueDegree_eq_finrank` | The bridge rewrites residue degree as finrank under the finite hypothesis. |
| `IsExtensionOfDiscreteValuationRings.valuationRing_ramificationIndex_le` | The valuation-ring inequality is the local numeric core of the `e*f` estimate. |
| `exists_source_value_group_unit_of_mem_valueGroup` | A value-group element is represented by a source unit, supplying the valuation computation witness. |
| `target_ring_unit_of_valuation_eq_one` | Valuation one characterizes units in the target DVR and closes the local argument. |

The two source conclusions are public; valuation lemmas are fine-grained proof infrastructure reused by
height-one localizations.  Witness-producing results remain existential and do not install a
uniformizer or value-group section globally.
