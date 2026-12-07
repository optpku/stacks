# Lemma 15.8.10 API

| Checked API | Design reason |
|---|---|
| `FittingIdeal.PrincipalTorsion.projectiveDimensionLE_one` | Isolates the homological bound for the original module from the later torsion decomposition. |
| `FittingIdeal.PrincipalTorsion.powerTorsion_eq_torsionBy` | Identifies the two canonical torsion notions as a proposition rather than choosing elements or exponents. |
| `FittingIdeal.PrincipalTorsion.torsionBy_projectiveDimensionLE_one` | Makes the inherited homological bound on the torsion submodule directly available. |
| `FittingIdeal.PrincipalTorsion.quotient_finiteLocallyFreeOfRank` | States the geometric structure of the quotient with the rank retained explicitly. |
| `FittingIdeal.PrincipalTorsion.nonempty_quotient_prod_torsionBy_equiv` | Uses `Nonempty` because the splitting is noncanonical; returning a bare equivalence as data would force an unjustified choice. |

The five clauses remain separate because they have different consumers and assumption strength.
This source is a pure owner recall with no local instance, notation, proof unit, or concrete data.
