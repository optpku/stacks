# API Rationale: Lemma 15.92.9

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.localizationAwayT_mulIso` | This is the user-facing currying isomorphism `RHom(A_f, RHom(A_g,K)) ~= RHom(A_fg,K)` and preserves the source order explicitly. |
| `CategoryTheory.DerivedCategory.LocalizationAway.tensorIso` | The tensor product formula for the two principal localizations is the algebraic primitive from which the internal-Hom isomorphism follows. |

Both are concrete isomorphism data rather than mere existence propositions. The closed structure and
fixed-right tensor model remain explicit parameters because the ambient derived category does not
canonically choose them; the facade installs no local alternatives.
