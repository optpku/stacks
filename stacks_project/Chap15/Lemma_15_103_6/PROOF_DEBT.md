# API Rationale: Lemma 15.103.6

| Recalled API | Design reason |
|---|---|
| `typed specialization of DerivedCategory.LocalizationAway.isGE_zero_of_smul_cone` | The source check specializes the arbitrary-cutoff criterion to zero and translates `IsGE 0` into vanishing of negative homology. |
| `DerivedCategory.LocalizationAway.homology` | Localized homology is exposed as the exact module object appearing in the away-localization hypothesis. |
| `DerivedCategory.LocalizationAway.isGE_of_smul_cone` | The general theorem accepts an arbitrary cutoff, making the owner reusable beyond the source's zero-degree case. |
| `DerivedCategory.LocalizationAway.isGE_zero_of_smul_cone` | The zero-cutoff companion removes routine integer normalization for the textbook application. |

The distinguished triangle, localized homology vanishing, and cone lower bound remain explicit
hypotheses.  The facade uses the canonical `isGE_iff` bridge rather than defining a second
homology-vanishing predicate.
