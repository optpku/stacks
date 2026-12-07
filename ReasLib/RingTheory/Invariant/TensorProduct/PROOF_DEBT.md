# Proof debt: invariant tensor products

The right-factor action and its fixed-subalgebra map are explicit data from
`ReasLib.RingTheory.Algebra.TensorProduct.RightAction.FixedPoints`.  This leaf contributes only
orbit-polynomial lifting and kernel propositions under `Algebra.IsInvariant`.

| Declaration | Proof body | Status |
| --- | --- | --- |
| `Algebra.IsInvariant.TensorProduct.pow_mem_lifts` | `:= sorry` | pending |
| `Algebra.IsInvariant.TensorProduct.exists_monic` | `:= sorry` | pending |
| `Algebra.IsInvariant.TensorProduct.kernel_pow` | `:= sorry` | pending |
| `Algebra.IsInvariant.TensorProduct.kernel_pow_of_eq_zero` | `:= sorry` | pending |

The first and third rows contain the substantive presentation arguments.  Polynomial-algebra
presentations and finite enumerations are proof-local; no chosen presentation is exported.  The
`FaithfulSMul S B` assumption remains confined to the kernel statements where coefficient
comparison requires injectivity of `algebraMap S B`.
