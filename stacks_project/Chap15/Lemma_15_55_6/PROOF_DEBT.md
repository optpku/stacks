# Lemma 15.55.6 integration

This chapter file is a recall facade and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `CharacterModule.opExact` | Exactness over an arbitrary ring must land in modules over `Rᵐᵒᵖ`; this is the weakest and primary bundled theorem. |
| `CharacterModule.exact_dual` | The additive-group exactness primitive is independent of scalar-ring bookkeeping and underlies both bundled versions. |
| `CharacterModule.exact` | The commutative-ring endofunctor theorem is retained as the ergonomic specialization used by symmetric module arguments. |
