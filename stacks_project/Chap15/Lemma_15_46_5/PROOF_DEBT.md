# Lemma 15.46.5 recall audit

| Recalled API | Design reason |
| --- | --- |
| `FieldExtension.PBasis.pthPowerMixedSubring.fractionSubfield_iInf_eq_frobenius` | States the intersection in the common ambient fraction field. |
| `FieldExtension.PBasis.pthPowerMixedSubring.fractionSubfield_directed` | Separates structural directedness from the p-basis-dependent clauses. |
| `FieldExtension.PBasis.pthPowerMixedSubring.moduleFinite` | Records the intrinsic finite extension required by later algebraic applications. |

The properties owner is publicly imported and in turn exposes the explicit
mixed-power data owner. There are no `:= sorry` proof units in this source
facade.
