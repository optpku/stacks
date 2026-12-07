# Proof Debt: Exact Pairings of Modules

The exact-pairing object is kept explicit.  The module-level comparison maps are built from the
chosen coevaluation/evaluation and the canonical `Module.Dual`; no theorem installs a hidden dual
or chooses a midpoint.  The commutative-ring layer is the reusable core, while the field layer
adds finite-dimensional and nondegeneracy consequences.

## API design

| API | Reuse | Design reason |
|---|---:|---|
| `ExactPairing.closedDualIso` | 5/5 | Identifies the closed-monoidal dual of a module with `Module.Dual` once, separating categorical and linear views. |
| `ExactPairing.fromCoevaluationFn` | 5/5 | Evaluates a raw coevaluation on a functional; this is the element-level primitive for the forward comparison. |
| `ExactPairing.fromCoevaluationFn_add` | 4/5 | Supplies additivity needed to bundle the primitive into a linear map. |
| `ExactPairing.fromCoevaluationFn_smul` | 4/5 | Supplies scalar compatibility needed for the same linear map. |
| `ExactPairing.fromCoevaluationLinear` | 5/5 | Bundles the explicit element formula without selecting any new data. |
| `ExactPairing.fromCoevaluation` | 5/5 | Converts the linear map to the canonical `ModuleCat` morphism used by categorical consumers. |
| `ExactPairing.fromModuleDualFn` | 5/5 | Specializes the raw formula to an exact pairing's chosen coevaluation. |
| `ExactPairing.fromModuleDualLinear` | 5/5 | Linear-map view of the exact-pairing comparison, useful for algebraic calculations. |
| `ExactPairing.fromModuleDual` | 5/5 | Module-category morphism from the canonical dual to the chosen left dual. |
| `ExactPairing.toModuleDualOfEvaluation` | 5/5 | Builds the inverse comparison from an arbitrary evaluation, exposing the closed adjunction route. |
| `ExactPairing.toModuleDual` | 5/5 | Specializes the inverse comparison to the exact pairing's evaluation. |
| `ExactPairing.moduleDualIso` | 5/5 | Bundles the two explicit maps; only triangle-law fields are deferred propositions. |
| `ExactPairing.left_finiteProjective` | 5/5 | Extracts the standard finite-projective consequence of having a dual, over the weakest ring core. |
| `ExactPairing.right_finiteProjective` | 5/5 | Symmetric finite-projective consequence for the other member. |
| `ExactPairing.fromModuleDual_apply` | 4/5 | Prevents opaque coercion expansion when a functional is applied to the coevaluation formula. |
| `ExactPairing.toModuleDual_apply` | 4/5 | Gives the corresponding evaluation formula on pure tensors. |
| `ExactPairing.evaluationLinear` | 4/5 | Field-only curried bilinear form view for finite-dimensional arguments. |
| `ExactPairing.evaluationLinear_apply` | 4/5 | Pure-tensor specification of the curried form. |
| `ExactPairing.left_finiteDimensional` | 3/5 | Field specialization of finite projectivity, matching the textbook dimension statement. |
| `ExactPairing.right_finiteDimensional` | 3/5 | Symmetric field specialization. |
| `ExactPairing.evaluationLinear_nondegenerate` | 4/5 | Records nondegeneracy at the bilinear-form boundary without changing the exact-pairing data. |

## Proof and data audit

The maps `closedDualIso`, `fromCoevaluationFn`, `fromCoevaluationLinear`, `fromCoevaluation`,
`fromModuleDualFn`, `fromModuleDualLinear`, `fromModuleDual`, `toModuleDualOfEvaluation`,
`toModuleDual`, `evaluationLinear` are explicit data.  `moduleDualIso` contains only
proposition-valued inverse laws.  Any `sorryAx` reported for a data declaration is inherited from
the explicit additivity, scalar, or triangle-law fields listed below; no `sorry` selects a module,
map, inverse, or basis.  The field consequences are propositions (apart from the explicitly
defined curried linear map).

All proof units in this file are exactly `:= sorry`:

`fromCoevaluationFn_add`, `fromCoevaluationFn_smul`, `moduleDualIso`'s two inverse laws,
`left_finiteProjective`, `right_finiteProjective`, `fromModuleDual_apply`, `toModuleDual_apply`,
`evaluationLinear_apply`, `left_finiteDimensional`, `right_finiteDimensional`, and
`evaluationLinear_nondegenerate`.

No public declaration adds a local instance or notation.
