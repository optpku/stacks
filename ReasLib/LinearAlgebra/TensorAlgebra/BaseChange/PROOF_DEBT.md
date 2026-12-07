# Proof debt: tensor algebra base change

| Declaration | Reason | Discharge route |
| --- | --- | --- |
| `IsBaseChange.tensorAlgebraEquiv` inverse laws | Both algebra maps are constructed using `TensorAlgebra.lift`, `AlgHom.liftEquiv`, and the inverse module base-change equivalence; only the two composition identities remain. | Apply tensor-algebra and tensor-product extensionality, then the generator lift rules and `IsBaseChange.equiv` inverse laws. |
| `IsBaseChange.tensorAlgebraEquiv_tmul_ι` | Generator computation is part of the public base-change API. | Apply `AlgHom.liftEquiv_tmul` and `TensorAlgebra.lift_ι_apply`. |
| `IsBaseChange.tensorAlgebraEquiv_symm_apply_ι` | The public inverse computation covers arbitrary target generators. | Apply `TensorAlgebra.lift_ι_apply` to the explicit inverse algebra map. |
