# Proof debt: underlying character-module maps

## API design

| Declaration | API reason |
|---|---|
| `CharacterModule.eval` | Double-character evaluation is fundamentally an additive-group map, independent of any scalar ring, so this is the lowest reusable data owner. |
| `CharacterModule.eval_apply` | The pointwise simp theorem prevents clients from unfolding the bundled additive map. |
| `CharacterModule.eval_injective` | Injectivity uses only character separation in an additive group; keeping it below `ModuleCat` makes it reusable for arbitrary scalar rings. |
| `CharacterModule.eval_map_smul` | The scalar compatibility is isolated as a theorem because it requires commutativity and is exactly the law needed to bundle `evalLinear`. |
| `CharacterModule.evalLinear` | This is the commutative-ring linear view of the additive owner. A separate definition avoids incorrectly claiming an `R`-linear endofunctor for arbitrary noncommutative `R`. |
| `CharacterModule.evalLinear_apply` | The pointwise formula is retained at the linear layer so downstream simplification does not cross abstraction boundaries. |
| `CharacterModule.evalLinear_injective` | The linear-map injectivity view saves callers from coercing back to the additive owner. |
| `CharacterModule.exact_dual` | The underlying exactness theorem takes an exact pair and surjectivity explicitly; these are proof hypotheses, not canonical instances, and the result is reusable before any categorical bundling. |

Both data owners are explicit wrappers around existing evaluation maps. Deferred statements are
proposition-valued, and no preimage, character, or splitting map is selected by a placeholder.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `CharacterModule.eval_apply`, `CharacterModule.eval_injective` | `ReasLib/Algebra/Module/CharacterModule/Evaluation.lean` | Compute additive evaluation and use characters to separate points. |
| `CharacterModule.eval_map_smul`, `CharacterModule.evalLinear_apply`, `CharacterModule.evalLinear_injective` | `ReasLib/Algebra/Module/CharacterModule/Evaluation.lean` | Verify commutative scalar compatibility and transfer the additive formulas. |
| `CharacterModule.exact_dual` | `ReasLib/Algebra/Module/CharacterModule/Exact.lean` | Apply exactness of linear precomposition over `ℤ` and identify it with character duality. |
