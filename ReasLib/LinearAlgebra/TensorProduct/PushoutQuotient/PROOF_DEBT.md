# Proof Debt: Tensor Products and Module Pushouts

## API rationale

The concrete quotient model is owned by
`ReasLib.Algebra.Category.ModuleCat.PushoutQuotient`. This companion leaf owns only tensor-specific
consequences. The quotient-level membership theorem is the elementwise core; the injectivity
theorem and the categorical variants prevent downstream consumers from rebuilding kernel and
comparison-isomorphism arguments.

## Proof-unit manifest

Every deferred proof is proposition-valued:

| Declaration | Required mathematical content |
|---|---|
| `ModuleCat.PushoutQuotient.mem_ker_inr_rTensor_iff` | Use right exactness of tensor product on the quotient presentation `range (f, -g)`, changing the relation witness by a sign. |
| `ModuleCat.PushoutQuotient.injective_inr_rTensor_iff` | Reformulate injectivity by kernel triviality and apply the membership theorem. |
| `ModuleCat.PushoutQuotient.mem_ker_pushoutInr_rTensor_iff` | Transport the quotient membership theorem across `PushoutQuotient.iso` and its right-leg compatibility. |
| `ModuleCat.PushoutQuotient.injective_pushoutInr_rTensor_iff` | Reformulate injectivity using the categorical membership theorem. |

All data (`difference`, `quotient`, the legs, and the comparison isomorphism) remains explicit and
is imported from the lower owner; no data declaration in this leaf contains `sorry`.
