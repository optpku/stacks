# Composition-series proof debt

All theorem obligations below are statement-stage placeholders. The data owners
`Module.CompositionSeries.factor`,
`Module.CompositionSeries.Factor.annihilatorPoint`, and
`Module.CompositionSeries.multiplicity` are explicit definitions and are audited
in `Factor.lean`. The `sorryAx` reported for `annihilatorPoint` is confined to its
proof-valued maximality field.

| Owner | Obligations |
| --- | --- |
| `Factor` | `factor_eq_quotient_submoduleOf`, `Factor.isSimple`, `Factor.annihilatorIsMaximal`, `Factor.annihilatorPoint_asIdeal`, `Factor.annihilatorPoint_eq_iff`, `Factor.nonemptyLinearEquivQuotientAnnihilator`, `Factor.nonemptyLinearEquivQuotient`, `multiplicity_pos_iff`, `sum_factorWeight_eq_finsum_multiplicity_nsmul`, `jordanHolderFactors` |
| `RestrictScalars` | `stepLength_eq_add_factorLength`, `length_eq_sum_factorLength` |
| `Localization` | `multiplicity_eq_length_localized`, `localizedLength_hasFiniteSupport`, `sum_factorWeight_eq_finsum_mul_length_localized`, `sum_factorWeight_eq_sum_mul_length_localized` |
| `ResidueField` | `Factor.length_overBase_eq_inertiaDeg` |
