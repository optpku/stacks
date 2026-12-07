# Lemma 15.6.5 API

This leaf records the sharp behavior of the unit of the module pullback adjunction: it is always
surjective for a surjective ring-pullback square, but it is not uniformly injective.

## API design reasons

| Declaration | Design reason |
|---|---|
| `surjectiveRingPullbackModuleAdjunctionMap_surjective` | Preserves the source-facing spelling and the exact historical adjunction expression for tag 08IG.  The reusable owner is `CategoryTheory.ModuleCat.Pullback.unit_app_surjective`, whose namespace removes the long global construction prefix. |
| `surjectiveRingPullbackModuleAdjunctionMap_not_injective_in_general` | Keeps the negative sharpness statement separate from surjectivity so downstream code cannot accidentally infer bijectivity.  The textbook counterexample is existential and source-specific, so it is not promoted as a parameterized ReasLib owner API. |

The parameters `S` and `L'` remain explicit because they are the mathematical square and module,
not inference data.  The commutative-ring structures stay as typeclass parameters.  No local
instance or notation is introduced.

The leaf directly imports the shared surjective-pullback adjunction owner because its first public
theorem is the source bridge to that API.  It also imports Lemma 15.5.4 to retain the historical
`module_tensor_pullback_adjunction` spelling in the source statement.  A broad `Mathlib` import is
unnecessary; `CrossRefAttribute` is imported directly for the 08IG metadata.

## Proof-unit manifest

The following declarations in `stacks_project/Chap15/Lemma_15_6_5.lean` have body exactly
`:= sorry`:

- `surjectiveRingPullbackModuleAdjunctionMap_surjective`;
- `surjectiveRingPullbackModuleAdjunctionMap_not_injective_in_general`.

Both declarations are proposition-valued.  This leaf introduces no concrete map, equivalence,
functor, instance, or structure requiring a concrete-data axiom audit.
