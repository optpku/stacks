# Lemma 15.55.9 integration

This chapter file directly recalls the explicit functorial embedding owner and has no local proof
debt.

| Recalled API | Design reason |
|---|---|
| `CharacterModule.Resolution.arrowFunctor` | The arrow-category functor records the explicit maps `M ⟶ J(M)` while retaining their functoriality. |
| `CharacterModule.Resolution.functorialInjectives` | The witness is a named value, not a global instance, so importing this construction does not choose it over other valid functorial injective embeddings. |
| `CharacterModule.Resolution.ι` | The natural transformation remains available separately for clients that need its components rather than the packaged property. |
| `CharacterModule.Resolution.ιAppValue_freeMk` | The pointwise generator formula is the fine-grained computation used to establish injectivity of every component. |
