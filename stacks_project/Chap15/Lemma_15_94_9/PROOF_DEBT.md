# API Rationale: Lemma 15.94.9

| Recalled API | Design reason |
|---|---|
| `ModuleCat.IsDerivedCompleteWithRespectTo.principalPowerIntersection_smul_completionKer_eq_bot` | The generic module theorem says the principal-power intersection kills no nonzero part of the completion kernel. |
| `ModuleCat.IsDerivedCompleteWithRespectTo.principalPowerIntersection_sq_eq_bot` | The square-zero ideal consequence is the compact intrinsic form used by later reducedness arguments. |

The kernel statement is retained as the fine-grained core; the square-zero intersection theorem is
a derived convenience. Both need only principal derived completeness and do not prematurely assume
classical adic completeness or reducedness.
