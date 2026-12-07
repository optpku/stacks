# Proof Debt: Finite-Type Dimension Formula

| Proof unit | Required mathematical content |
| --- | --- |
| `PrimeSpectrum.height_add_residueFieldTrdeg_le_of_finiteType` | Apply the finite-type dimension inequality to the contracted prime and use `Ideal.ResidueField.trdeg` for the canonical residue-field algebra. |
| `PrimeSpectrum.height_add_residueFieldTrdeg_eq_of_universallyCatenary` | Upgrade the preceding inequality to equality by universal catenarity, preserving the same canonical residue-field transcendence degree. |
| `Ideal.ResidueField.DimensionFormula.finiteType_le` | Transport the prime-spectrum statement along `q.LiesOver p` and identify the generic term with the named fraction-ring transcendence degree. |
