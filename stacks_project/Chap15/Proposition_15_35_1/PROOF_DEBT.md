# Proposition 15.35.1 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Algebra.geometricallyRegularLocalRing_tfae_of_charP` | Preserves the source's four equivalent positive-characteristic criteria as one symmetric TFAE theorem. |
| `Algebra.H1Cotangent.ResidueField.toCotangent_injective_iff` | Connects the library-facing homology map to the maximal-ideal cotangent map used in the source formulation. |
| `KaehlerDifferential.residueFieldComparison` | Supplies the canonical differential comparison in the fourth condition as explicit map data. |

The chapter does not choose a purely inseparable extension, cotangent basis, or
maximal-ideal presentation. Prime-field instance alignment remains internal to
the TFAE owner.
