# Lemma 15.55.7 integration

This chapter recalls the layered character-module evaluation API and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `CharacterModule.eval_injective` | The mathematical core depends only on the additive group, so injectivity remains below all linear and category-level bundling. |
| `CharacterModule.opEvaluationLinear` | The arbitrary-ring linear map targets the opposite-ring bidual, retaining validity without assuming commutativity. |
| `CharacterModule.opEvaluationApp` | The bundled `ModuleCat` component is separate from the raw linear map so categorical consumers do not rebuild object coercions. |
| `CharacterModule.opEvaluationApp_injective` | Elementwise injectivity is exposed as a Prop theorem, avoiding extraction from a categorical mono when ordinary functions are sufficient. |
| `CharacterModule.mono_opEvaluationApp` | The categorical mono instance is the interface needed by exactness and functor arguments; it is derived from, but not conflated with, function injectivity. |
| `CharacterModule.evalLinear_injective` | This commutative-ring specialization serves linear-map callers that neither need the opposite-ring target nor `ModuleCat` bundling. |
| `CharacterModule.evaluation` | The natural transformation packages evaluation uniformly over bundled modules, making naturality reusable instead of pointwise reproved. |
| `CharacterModule.evaluation_app_injective` | Componentwise injectivity is retained as the convenient Prop view of the natural transformation for downstream element arguments. |
