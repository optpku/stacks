# API Rationale: Remark 15.91.7

| Recalled API | Design reason |
|---|---|
| `AdicCompletion.principalAdicCompletion_algebraMap_mem_nonZeroDivisors` | Regularity of the distinguished element after completion is the reusable ring-theoretic primitive. |
| `LocalizedModule.Away.BeauvilleLaszlo.principalAdicCompletion_isGlueingPair_of_mem_nonZeroDivisors` | This theorem packages the exact downstream consequence needed by formal glueing, while retaining membership in `nonZeroDivisors` as explicit evidence. |

The `nonZeroDivisors` scope is opened locally because it controls notation only; it is not a new
mathematical instance. The witness `hf` stays explicit since regularity of a selected element is
not canonical typeclass data.
