# Proof Debt: Relative Base Change

| API | Proof route |
|---|---|
| `Algebra.TensorProduct.baseChangeLeftMap_tmul` | Compute the explicit algebra map on pure tensors. |
| `Algebra.TensorProduct.baseChangeLeftMap_surjective` | Use tensor-product induction and lift left factors through the original surjective map. |
| `Module.FinitePresentationRelativeTo.trans` | Compose finite polynomial presentations across the intermediate finitely presented algebra. |
| `Module.FinitePresentationRelativeTo.baseChange` | Base change a presentation and its finitely presented module along the target algebra map. |
| `Module.FinitePresentationRelativeTo.baseChangeBaseRing` | Base change both the polynomial presentation and module from `R` to `R'`. |

The data owner `Algebra.TensorProduct.baseChangeLeftMap` is an explicit composite of canonical
tensor-product algebra maps and has no declaration-level proof placeholder. The five deferred
declarations above are equations, surjectivity, or finite-presentation propositions.
