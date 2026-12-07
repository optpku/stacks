# Coefficient-field sections: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `exists_residueField_section_of_isCompleteLocalRing_of_isSeparableOver` | Exposes the coefficient-field result as existence of a ground-field algebra section of the canonical residue map. |

The theorem returns an `AlgHom`, rather than a bare ring homomorphism, so the
chosen ground-field structure is preserved in the statement. The section and
its right-inverse law remain under `Exists`; no coefficient field is selected
as global data and no algebra instance is synthesized from the theorem.

Completeness and locality are bundled by `IsCompleteLocalRing`; residue-field
separability is a canonical typeclass hypothesis because it is a property of
the fixed extension `k -> ResidueField A`.

## Exact proof-unit manifest

The declaration
`exists_residueField_section_of_isCompleteLocalRing_of_isSeparableOver` in
`ReasLib/RingTheory/Completion/CoefficientField.lean` has body exactly
`:= sorry`.
