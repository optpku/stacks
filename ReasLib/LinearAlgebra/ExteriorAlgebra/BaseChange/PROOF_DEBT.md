# Proof debt: exterior algebra base change

| Declaration | Reason | Discharge route |
| --- | --- | --- |
| `IsBaseChange.exteriorAlgebraEquiv` | Both algebra maps are constructed; the inverse generator map's square-zero law and the two inverse laws remain unproved. | Prove that base change preserves the square-zero generator relation by tensor induction and exterior anticommutation, then compare both compositions on generators using `ExteriorAlgebra.hom_ext`, `AlgHom.liftEquiv`, and `IsBaseChange.equiv`. No invertibility of `2` is needed. |
| `IsBaseChange.exteriorAlgebraEquiv_tmul_ι` | Generator computation is part of the public base-change API. | Apply `AlgHom.liftEquiv_tmul` and `ExteriorAlgebra.lift_ι_apply`. |
| `IsBaseChange.exteriorAlgebraEquiv_symm_apply_ι` | The inverse lift uses the actual inverse `IsBaseChange.equiv`. | Apply `ExteriorAlgebra.lift_ι_apply` to the inverse generator map. |
