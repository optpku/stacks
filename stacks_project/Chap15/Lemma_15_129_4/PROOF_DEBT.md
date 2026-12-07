# API Rationale: Lemma 15.129.4

| Recalled API | Design reason |
|---|---|
| `Module.Projective.existsCyclicFreeSummandOfPerturbation` | After a controlled perturbation, a chosen element generates a cyclic free direct summand, with the perturbation and splitting supplied existentially. |

Neither the perturbation nor the complement is canonical.  The theorem packages the exact local
existence fact without promoting a generator or splitting to persistent data.
