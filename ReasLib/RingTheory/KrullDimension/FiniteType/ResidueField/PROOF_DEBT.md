# Proof Debt: Residue-Field Order

The owner adds only Prop-valued order statements and chooses no prime ideals or residue-field
representatives.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `ResidueField/Order` | `PrimeSpectrum.trdeg_residueField_strictAnti`, `Algebra.FiniteType.trdeg_residueField_lt_of_lt` | Identify residue-field transcendence degree with prime-spectrum coheight using the finite-type residue-field bridge, then apply `Order.coheight_strictAnti`; specialize the point statement to prime ideals. |
