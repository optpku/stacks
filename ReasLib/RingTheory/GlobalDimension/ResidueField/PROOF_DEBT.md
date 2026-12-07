# Proof Debt: Residue-Field Projective Dimension

| Owner | Proof unit | Required mathematical content |
| --- | --- | --- |
| `GlobalDimension/ResidueField` | `IsLocalRing.finrank_cotangentSpace_le_projectiveDimension_residueField`, `IsLocalRing.not_hasProjectiveDimensionLT_finrank_cotangentSpace` | Compare the top exterior class of the cotangent space with a minimal residue-field resolution, or equivalently use the Koszul comparison to rule out a shorter projective-dimension bound. |
| `GlobalDimension/ResidueField` | `IsLocalRing.projectiveDimension_residueField_le_ringKrullDim`, `IsLocalRing.projectiveDimension_residueField_le_ringKrullDim_of_ne_top` | Choose a finite free minimal resolution, apply the Buchsbaum--Eisenbud criterion to its top differential, and bound the resulting regular sequence by Krull dimension.  For the finite bridge, use `projectiveDimension_ne_top_iff` to obtain a canonical finite bound, then apply the exact-value theorem and monotonicity. |
