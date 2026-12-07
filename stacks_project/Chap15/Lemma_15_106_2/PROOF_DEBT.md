# API Rationale: Lemma 15.106.2

| Recalled API | Design reason |
|---|---|
| `typed greatest-property specialization of Subalgebra.maximalWeaklyEtale` | The source check records that the distinguished subalgebra is the greatest weakly-etale subalgebra. |
| `Subalgebra.maximalWeaklyEtale` | The supremum construction is canonical concrete subalgebra data and therefore has a single owner. |
| `Subalgebra.maximalWeaklyEtale.weaklyEtale` | The supremum itself carries the canonical weakly-etale instance needed by later field criteria. |
| `Subalgebra.maximalWeaklyEtale.le` | Any weakly-etale subalgebra maps into the maximal one through a direct order theorem. |
| `Subalgebra.maximalWeaklyEtale.mem_iff` | Membership is characterized without forcing callers to unfold the supremum over all subalgebras. |

The concrete supremum is canonical, while its greatest property, instance, and membership theorem
are proposition-level interfaces.  No enumeration of subalgebras or selected finite-stage
presentation is exposed.
