# Complete regular local ring presentations: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `IsRegularLocalRing.MvPowerSeries.exists_residueField_ringEquiv_of_ringChar_eq` | Gives the coefficient-free equal-characteristic presentation as a ring equivalence over the residue field. |
| `IsRegularLocalRing.MvPowerSeries.exists_algEquiv_of_residueField_bijective` | Upgrades to an algebra equivalence when a coefficient field is already represented by a bijective residue-field map. |
| `exists_algEquiv_mvPowerSeries_residueField_of_isSeparableOver_of_isRegularLocalRing` | Combines the coefficient-field existence theorem with the presentation and reindexes the finite variables by `Fin d` for the source theorem. |

The two reusable core theorems quantify over an arbitrary finite variable type
`sigma`; this avoids committing library consumers to a particular enumeration.
The source-facing corollary returns `Fin d` because the textbook statement
records the embedding dimension numerically.

All equivalences occur under `Exists`/`Nonempty`. They are therefore
Prop-valued existence results, not chosen power-series coordinates. The first
core theorem uses `RingEquiv` because no coefficient-field algebra structure
has been chosen; the second and the source corollary use `AlgEquiv` precisely
when that scalar structure is part of the hypotheses.

## Exact proof-unit manifest

The following three declarations in
`ReasLib/RingTheory/Completion/RegularPresentation.lean` have bodies exactly
`:= sorry`:

1. `IsRegularLocalRing.MvPowerSeries.exists_residueField_ringEquiv_of_ringChar_eq`
2. `IsRegularLocalRing.MvPowerSeries.exists_algEquiv_of_residueField_bijective`
3. `exists_algEquiv_mvPowerSeries_residueField_of_isSeparableOver_of_isRegularLocalRing`
