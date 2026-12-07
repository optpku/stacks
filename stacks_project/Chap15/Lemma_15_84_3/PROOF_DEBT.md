# API Rationale: Lemma 15.84.3

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IsPerfect.isPerfectOver_of_flat_of_finitePresentation` | Source-faithful specialization from absolute perfectness under the chapter's flat finite-presentation setup. |
| `CategoryTheory.DerivedCategory.IsPerfect.tensor_isPerfectOver_of_flat_of_finitePresentation` | Source-faithful tensor closure specialization under the same setup. |
| `CategoryTheory.DerivedCategory.IsPerfect.isPerfectOver` | Weaker canonical implication retaining only the hypotheses mathematically needed by the owner. |
| `CategoryTheory.DerivedCategory.IsPerfect.tensor_isPerfectOver` | Weaker canonical tensor-action theorem for downstream reuse outside the chapter setup. |

The paired source and canonical views preserve textbook traceability without forcing redundant
flatness or finite-presentation assumptions into the reusable roots.
