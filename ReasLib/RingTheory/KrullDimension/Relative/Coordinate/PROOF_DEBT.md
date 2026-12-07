# Proof Debt: Coordinate-Normalized Quasi-Finite Charts

| Proof unit | Required mathematical content |
|---|---|
| `RelativeDimensionAt.exists_quasiFinite_localized_comap_eq_tailIdeal_of_trdeg` | Starting from the quasi-finite polynomial chart at the given relative dimension, apply finite-variable Noether normalization over the residue field with the supplied index equality, spread the coordinate change across localizations, and identify the contraction with the base prime plus the tail ideal indexed by `r`. |
| `RelativeDimensionAt.exists_quasiFinite_localized_comap_eq_tailIdeal` | Specialize the source-faithful theorem at `r = Ideal.ResidueField.trdegToNat (q.asIdeal.under R) q.asIdeal`. |
