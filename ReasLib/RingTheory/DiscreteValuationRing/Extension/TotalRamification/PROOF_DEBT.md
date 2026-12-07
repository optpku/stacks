# Proof debt: total ramification over a DVR

## Proof-unit manifest

| Declaration | Owner file |
| --- | --- |
| `DVR.Field.IsTotallyRamified.unique_branch` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/TotalRamification.lean` |
| `DVR.Field.IsTotallyRamified.residue_bijective` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/TotalRamification.lean` |
| `DVR.Field.IsTotallyRamified.residue_algebraMap_bijective` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/TotalRamification.lean` |
| `DVR.Field.IsTotallyRamified.residueFieldEquiv_apply` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/TotalRamification.lean` |
| `DVR.Field.IsTotallyRamified.spec` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/TotalRamification.lean` |
| `DVR.Field.IsTotallyRamified.iff_forall` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/TotalRamification.lean` |
| `DVR.Field.IsTotallyRamified.ramificationIdx_eq_finrank` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/TotalRamification.lean` |
| `DVR.Field.IsTotallyRamified.of_fractionRing` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/TotalRamification.lean` |

`residueFieldAlgEquiv` and `residueFieldEquiv` are explicit canonical data built with
`AlgEquiv.ofBijective`; no equivalence is replaced wholesale by `sorry`. Their inverse and law
fields inherit the proposition-valued bijectivity debt listed above, while the forward map is the
named residue-field map and is exposed by `residueFieldEquiv_apply`.
