# API integration rationale: Lemma 10.69.6

| Chapter surface | Canonical owner | Design reason |
| --- | --- | --- |
| `isWeaklyRegular` | `IsQuasiRegular.isWeaklyRegular` (chapter owner) plus `IsWeaklyRegular.cons` | The public strengthening keeps only the local/Noetherian/finite-module assumptions and the maximal-ideal membership predicate.  Its recursive quotient data is explicit rather than hidden in a package or local instance. |
| singleton ideal containment in the induction | `Ideal.ofList_le_iff` | The quotient local-ring instance needs `Ideal.ofList [r] ≤ maximalIdeal`; the list-generated ideal owner expresses this pointwise and avoids unfolding `Ideal.ofList` in the chapter proof. |
| `isRegular_of_mem_maximalIdeal` | `IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal` | Regularity is a canonical consequence of weak regularity in the maximal ideal; the chapter theorem is a short source-facing composition, not a second regular-sequence definition. |
| `headVariable_smul_associatedGradedClass_eq_zero_of_smul_eq_zero` | associated-graded internal action bridges | The statement retains the polynomial variable, public comparison equivalence, stage representative, and zero conclusion.  Its old proof unfolded a chapter-local coefficient sum and became brittle after the transported ReasLib action became canonical, so only the Prop proof remains deferred. |

The recursive induction keeps the quotient module, mapped tail, length bound, and maximal-ideal
transport as concrete statement data.  The remaining `sorry` tokens are proof obligations only; no
carrier, map, quotient, or instance is selected by `Classical.choice` in this chapter facade.
