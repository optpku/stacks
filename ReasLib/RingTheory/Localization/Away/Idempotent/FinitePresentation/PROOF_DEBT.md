# Finite-presentation idempotent localizations

| API | Role | Design reason |
| --- | --- | --- |
| `Algebra.FinitePresentation.exists_idempotent_localizationAway_of_surjective_of_flat` | algebra-view bridge | The three Chap15 consumers need the explicit `e` and `IsLocalization.Away e S` view. The sibling map-level predicate remains the lower owner; this theorem keeps the source's flatness, finite-presentation, algebra, and surjectivity inputs without exposing a chosen kernel proof or a local instance. |

The result is an existence proposition, so `:= sorry` is proof debt rather than hidden computational data. The shorter name is namespaced by `Algebra.FinitePresentation`; the Stacks-facing longer name remains in Chap10 as a source bridge.

## Proof-unit manifest

| Declaration | File | Proof status |
| --- | --- | --- |
| `Algebra.FinitePresentation.exists_idempotent_localizationAway_of_surjective_of_flat` | `ReasLib/RingTheory/Localization/Away/Idempotent/FinitePresentation.lean` | `:= sorry` |
| `exists_idempotent_localizationAway_of_surjective_of_flat_of_finitePresentation` | `stacks_project/Chap10/Lemma_10_143_9.lean` | source-facing bridge, `:= sorry` |
