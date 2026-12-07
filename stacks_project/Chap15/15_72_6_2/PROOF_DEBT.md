# API Rationale: Equation 15.72.6.2

| Recalled API | Design reason |
|---|---|
| `Module.Differential.tensorDifferential_single_tmul` | Exact source formula on a homogeneous cochain and pure tensor, including all three Koszul signs. |
| `CochainComplex.HomComplex.Cochain.δ_single` | Fine-grained Hom-complex differential formula owned by the underlying cochain API. |
| `HomologicalComplex.mapBifunctor.d_eq` | Generic tensor-total differential identity from which the pure-tensor specialization is computed. |

No chapter-local tensor differential is introduced; the equation is a direct recall of the
coordinate owner.
