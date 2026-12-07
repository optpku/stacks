# Proof Debt: Integrality over an Ideal

| Proof unit | Required mathematical content |
| --- | --- |
| `ReesAlgebra.polynomialMap_apply` | Unfold the explicit composite and identify it with coefficientwise polynomial mapping. |
| `RingHom.IsIntegralOverIdeal.mono` | Apply monotonicity of ideal powers to the coefficient conditions. |
| `RingHom.isIntegralOverIdeal_top_iff` | Remove the vacuous coefficient conditions over the unit ideal. |
| `RingHom.isIntegralOverIdeal_bot_iff` | Identify a monic zero-ideal equation with a pure power of `X`. |
| `RingHom.isIntegralOverIdeal_iff_rees` | Homogenize the coefficient equation in one direction and use Mathlib's Rees-integrality polynomial theorem in the other. |
| `RingHom.isIntegralOverIdeal_zero` | Use the polynomial `X`. |
| `RingHom.IsIntegralOverIdeal.add` | Transfer closure under addition through the explicit Rees-algebra map. |
| `RingHom.IsIntegralOverIdeal.neg` | Transport a defining equation through negation. |
| `RingHom.IsIntegralOverIdeal.sub` | Combine addition and negation. |
| `RingHom.IsIntegralElem.mul_isIntegralOverIdeal` | View an ordinarily integral multiplier as integral over the Rees algebra and multiply. |
| `RingHom.IsIntegralOverIdeal.smul` | Rewrite scalar multiplication as multiplication by an algebra-map value. |
| `RingHom.mem_integralOverIdealSubmodule` | Unfold the carrier of the canonical submodule. |
| `RingHom.isIntegralOverIdeal_of_mem_map` | Apply `Polynomial.exists_monic_aeval_eq_zero_forall_mem_pow_of_mem_map` after the integral ring hom supplies the algebra instance. |

`RingHom.integralOverIdealSubmodule` has explicit carrier data. Its possible
`sorryAx` dependency is confined to the three `Submodule` law fields supplied
by the named Prop-valued proof units above.
