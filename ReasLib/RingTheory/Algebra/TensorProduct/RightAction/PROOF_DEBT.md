# Proof debt: right-factor tensor actions

`algHom` is the explicit `Algebra.TensorProduct.lTensor` map.  The monoid homomorphism and scoped
`MulSemiringAction` reuse that map as their carrier; their `sorryAx` dependencies are confined to
the proposition-valued identity and multiplication laws.  No action is selected globally.

| Declaration | Proof body | Status |
| --- | --- | --- |
| `Algebra.TensorProduct.RightAction.ringHom_one` | `:= sorry` | pending |
| `Algebra.TensorProduct.RightAction.ringHom_mul` | `:= sorry` | pending |
| `Algebra.TensorProduct.RightAction.smul_tmul` | `:= sorry` | pending |
| `Algebra.TensorProduct.RightAction.includeLeft_smul` | `:= sorry` | pending |
| `Algebra.TensorProduct.RightAction.includeRight_smul` | `:= sorry` | pending |
| `Algebra.TensorProduct.RightAction.smulCommClass` | `:= sorry` | pending |

The last fact is exposed only through the opt-in `Algebra.TensorProduct.RightAction` scope, matching
the scoped action and avoiding competition with a left-factor tensor action.
