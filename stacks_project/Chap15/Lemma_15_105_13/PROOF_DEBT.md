# API Rationale: Lemma 15.105.13

| Recalled API | Design reason |
|---|---|
| `typed specialization of Algebra.Unramified.of_tensorSquareMul_flat` | Finite type plus flat tensor-square multiplication yields the canonical unramified predicate. |
| `typed specialization of Algebra.Etale.of_tensorSquareMul_flat` | Finite presentation and algebra flatness strengthen the same primitive hypothesis to etaleness. |
| `typed specialization of Algebra.WeaklyEtale.etale_of_finitePresentation` | The class-level theorem packages both flatness hypotheses and shows finite presentation is the only additional input. |

The three interfaces reflect increasing bundled structure rather than duplicate conclusions.
Finiteness assumptions are canonical algebra classes; the map-flatness witness remains explicit in
the two primitive forms.
