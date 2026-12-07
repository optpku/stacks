# API Rationale: Lemma 15.90.4

| Recalled API | Design reason |
|---|---|
| `KoszulComplex.baseChangeUnit_quasiIso_of_quotientMap_bijective` | Koszul-complex quasi-isomorphism criterion under flat quotient-preserving base change. |
| `LocalizedModule.Away.Cech.Alternating.extended_baseChangeUnit_quasiIso_of_quotientMap_bijective` | Parallel criterion for the extended alternating Cech complex. |

The two complexes retain separate owners because their comparison maps and computational uses
differ, while the shared hypotheses remain visibly aligned.
