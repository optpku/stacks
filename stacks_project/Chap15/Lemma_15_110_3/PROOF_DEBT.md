# API Rationale: Lemma 15.110.3

| Recalled API | Design reason |
|---|---|
| `typed specialization of RingHom.Flat.Local.equidimensional_quotient` | Every source prime receives an equidimensional target quotient under the exact flat local hypotheses. |
| `typed specialization of RingHom.Flat.Local.catenarySpace` | The source catenary conclusion is exposed independently of equidimensionality. |
| `typed specialization of RingHom.Flat.Local.equidimensionalSpace` | The companion theorem transfers equidimensionality to the source spectrum. |
| `RingHom.Flat.Local.isNoetherianRing` | Noetherianity descends through the same flat local map and is a reusable prerequisite for the other conclusions. |
| `RingHom.Flat.Local.equidimensional_quotient` | The generic map-level theorem owns quotient equidimensionality at an arbitrary source prime. |
| `RingHom.Flat.Local.catenarySpace` | Catenarity transfer remains atomic because it has consumers without an equidimensional target conclusion. |
| `RingHom.Flat.Local.equidimensionalSpace` | Equidimensionality transfer is likewise an independent canonical space property. |

The three source clauses are separate map-level consequences, not one conjunction.  Flatness of the
explicit algebra map is passed as evidence, while local, Noetherian, catenary, and equidimensional
structures are canonical ambient instances.
