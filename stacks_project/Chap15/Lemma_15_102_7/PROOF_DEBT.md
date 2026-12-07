# API Rationale: Lemma 15.102.7

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IdealPower.Action.existsFactorization` | The high-level theorem existentially supplies a sufficiently deep inclusion factorization, avoiding selection of a cutoff or factor map. |
| `typed specialization of CategoryTheory.DerivedCategory.IdealPower.Action.existsFactorization` | The source check confirms the exact Noetherian and finite-module assumptions with ideal and module explicit. |
| `CategoryTheory.DerivedCategory.IdealPower.Action.idealAction` | The ordinary action map records multiplication of an ideal with a module before deriving. |
| `CategoryTheory.DerivedCategory.IdealPower.Action.derivedAction` | The derived-category morphism is the canonical intermediate through which the deep inclusion factors. |
| `CategoryTheory.ModuleCat.DerivedAction.Complex.derivedAction` | The complex-level construction owns the representative morphism used to define the derived action. |
| `CategoryTheory.ModuleCat.DerivedAction.Complex.derivedActionIso` | The comparison isomorphism identifies the chosen complex model with the canonical derived action without declaring them definitionally equal. |

The factorization conclusion is existential because its cutoff is noncanonical.  Ordinary, complex,
and derived action maps are separate layers so computations can remain at the weakest abstraction
level and the chapter does not install a fixed derived-tensor model.
