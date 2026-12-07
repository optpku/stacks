# Proof debt and API rationale: `MvPolynomial.Tensor`

| API | Reason for the layer | Downstream reuse |
| --- | --- | --- |
| `MvPolynomial.scalarRTensor` | Gives the standard coefficient-family spelling for `TensorProduct.finsuppScalarLeft`; it does not duplicate the tensor carrier or choose a basis. | Polynomial actions on tensor sources and coefficientwise injectivity arguments. |
| `scalarRTensor_apply_tmul_apply` | Names the pure-tensor computation that consumers otherwise have to rediscover by unfolding `Finsupp` and `TensorProduct`. | Multiplication-by-`X` coefficient recurrences. |
| `scalarRTensor_symm_apply_single` | Names the inverse computation on a single-support coefficient family, the normal form used by finite `Finsupp` expansions. | Monomial tensor expansions in base-change and associated-graded source arguments. |
| `scalarRTensor_injective` | Exposes the linear-equivalence injectivity at the same namespace boundary, so proofs can apply it without knowing the underlying owner. | Zero-kernel arguments for polynomial variables. |
| `TensorProduct.exists_sum_tmul_monomial` | Promotes the repeated finite-support normal form in the tensor orientation used by graded source maps.  The coefficient family is explicit `Finsupp` data, while the existence statement remains Prop-valued. | Quasi-regular base change and counterexample source expansions, without importing chapter namespaces. |

The only deferred proof is the Prop-valued injectivity bridge.  The equivalence itself is a
deterministic abbreviation over Mathlib's `TensorProduct.finsuppScalarLeft`.
