# API Rationale: Lemma 15.95.6

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.DerivedCompletion.Adic.comparison` | The canonical map compares classical adic completion with derived completion for the selected object. |
| `DerivedCategory.DerivedCompletion.Adic.comparison_isIso_of_finite_tensor_flat` | Finite generation and tensor-flatness are the generic hypotheses ensuring the explicit comparison is invertible. |
| `DerivedCategory.DerivedCompletion.Adic.comparison_isIso_localizationAway_of_finite` | The localization-away specialization packages the common finite-module case without repeating flatness setup. |
| `DerivedCategory.DerivedCompletion.Adic.toDerivedCompletion_comp_comparison` | The unit compatibility equation specifies that the comparison is the canonical factorization of classical completion. |

The comparison map is concrete data; generic and specialized invertibility results remain separate
Prop layers. The public equation prevents an arbitrary isomorphism from masquerading as the
completion comparison.
