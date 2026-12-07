# Proof debt: right-action tensor fixed points

The fixed subalgebra and its left-factor map are concrete data owners.  Later
invariant-theory hypotheses identifying these fixed points with another
algebra remain outside this structural leaf.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `Algebra.TensorProduct.RightAction.fixedSubalgebra` | Canonical fixed-point subalgebra for the scoped right-factor action.  It reuses `FixedPoints.subalgebra` rather than defining a second carrier. | explicit bundled data |
| `Algebra.TensorProduct.RightAction.includeLeft_mem_fixed` | Membership law showing that left tensors are fixed; separated so the codomain restriction is auditable. | `:= sorry` |
| `Algebra.TensorProduct.RightAction.toFixed` | Concrete codomain-restricted `AlgHom` from the left factor.  The underlying function is `includeLeft`; any inherited `sorryAx` is confined to the membership proof used by `codRestrict`. | explicit data with Prop-law debt |
| `Algebra.TensorProduct.RightAction.coe_toFixed` | Pointwise coercion specification, the primary computation rule for the codomain-restricted map. | `:= sorry` |
| `Algebra.TensorProduct.RightAction.val_comp_toFixed` | Bundled composition specification for map-level rewriting. | `:= sorry` |
| `Algebra.TensorProduct.RightAction.ker_toFixed` | Kernel invariance under codomain restriction, avoiding repeated subtype coercion arguments. | `:= sorry` |

Only a monoid semiring action and scalar-commutation law are required.  No
finite-group, field, or invariant-ring equality assumptions are added to the
structural owner.

## Proof-unit manifest

1. `Algebra.TensorProduct.RightAction.includeLeft_mem_fixed` --
   `ReasLib/RingTheory/Algebra/TensorProduct/RightAction/FixedPoints.lean`.
2. `Algebra.TensorProduct.RightAction.coe_toFixed` -- same file.
3. `Algebra.TensorProduct.RightAction.val_comp_toFixed` -- same file.
4. `Algebra.TensorProduct.RightAction.ker_toFixed` -- same file.
