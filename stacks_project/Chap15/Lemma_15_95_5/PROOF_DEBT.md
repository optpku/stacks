# API Rationale: Lemma 15.95.5

| Recalled API | Design reason |
|---|---|
| `ModuleCat.IsDerivedCompleteWithRespectTo.isAdicComplete_of_finite_quotient` | A derived-complete module finite over a finite quotient upgrades to classical adic completeness; this is the direct source-facing bridge. |
| `ModuleCat.IsDerivedCompleteWithRespectTo.moduleFinite_over_adicCompletion_of_finite_quotient` | The theorem exposes finiteness over the completed base ring, the natural scalar ring after completion. |
| `ModuleCat.IsDerivedCompleteWithRespectTo.moduleFinite_adicCompletion_of_finite_quotient` | The completion of the module is finite, an independent reusable consequence even before identifying it with the module. |
| `IsAdicComplete.moduleFinite_of_finite_quotient` | The classical-completeness variant removes derived-category hypotheses for callers already carrying `IsAdicComplete`. |

The owner separates completeness, finiteness over the completion, and finiteness of the completed
module. Finite quotient data remains canonical typeclass structure; no chapter-local `letI` or
reverse import is required.
