# Lemma 15.23.3 API rationale

This entry is a recall and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Module.Dual.eval_surjective_of_isDiscreteValuationRing` | Preserves the exact DVR formulation and tag used by the source. |
| `Module.Dual.eval_surjective_of_isPrincipalIdealRing` | Records the stronger reusable owner: the proof uses the PID structure, while DVR is only a specialization. |

Both statements keep the module merely finite; freeness or torsion-freeness is
an output-side proof detail and is not forced on callers.
