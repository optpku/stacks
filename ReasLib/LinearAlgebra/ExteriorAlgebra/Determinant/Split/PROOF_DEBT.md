# Proof Debt: Split-Sum Determinant Comparison

This manifest covers the split determinant comparison and signed symmetry for tag `0FJE`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `Module.Determinant.Split.splitIso_spec` | Specialize `Module.Determinant.tensorIsoOfExact_spec` to `LinearMap.inl` and `LinearMap.snd`. | `:= sorry` specification proposition |
| `Module.Determinant.Split.commutes` | Check pure tensors, expand both split comparison formulas, use exterior graded commutativity under `LinearEquiv.prodComm`, and identify the resulting sign with the projective determinant of `-id` on `M ⊗ N`. | `:= sorry` coherence proposition |
| `Module.Determinant.Split.commutes_apply` | Evaluate `commutes` on the supplied tensor and simplify composition. | `:= sorry` computation proposition |

## Data audit

`splitIso` is an explicit specialization of the exact-row determinant comparison.  `switchSign` is
the explicit projective determinant of `-LinearMap.id`, and `switchMap` is the explicit composite
of scalar multiplication with `TensorProduct.comm`.  No datum is introduced by a whole-declaration
`sorry`; only their specification and coherence propositions remain deferred.
