# Proof debt: symmetric algebra base change

| Declaration | Reason | Discharge route |
| --- | --- | --- |
| `IsBaseChange.symmetricAlgebraEquiv` inverse laws | Both algebra maps are constructed using `SymmetricAlgebra.lift`, `AlgHom.liftEquiv`, and the inverse module base-change equivalence; only the two composition identities remain. | Apply symmetric-algebra and tensor-product extensionality, then the generator lift rules and `IsBaseChange.equiv` inverse laws. |
| `IsBaseChange.symmetricAlgebraEquiv_tmul_ι` | Generator computation is part of the public base-change API. | Apply `AlgHom.liftEquiv_tmul` and `SymmetricAlgebra.lift_ι_apply`. |
| `IsBaseChange.symmetricAlgebraEquiv_symm_apply_ι` | The public inverse computation covers arbitrary target generators. | Apply `SymmetricAlgebra.lift_ι_apply` to the explicit inverse algebra map. |
