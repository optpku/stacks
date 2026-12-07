# Lemma 15.23.4 API rationale

This entry is a tagged owner recall and contains no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Module.IsReflexive.localization_tfae` | A single `List.TFAE` keeps global, prime-local, and maximal-local reflexivity synchronized. |
| `Module.IsReflexive.atPrime_iff_bijective_eval` | This lower-level bridge lets proofs work with the localized canonical evaluation map without unfolding reflexivity. |

The bridge uses finite presentation, while the chapter TFAE uses Noetherianity
to obtain it from finite generation.  Keeping those layers separate avoids an
unnecessary Noetherian assumption in the reusable bridge.
