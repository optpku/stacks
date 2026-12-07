# API rationale: Lemma 10.78.9

The reusable owner is `TensorProduct.rTensorHomToHomRTensor_bijective` in
`ReasLib.LinearAlgebra.TensorProduct.Contraction`.

* The owner is stated over `[CommSemiring R]` and additive-monoid modules because the
  finite-projective retract argument and Mathlib's comparison map do not use additive inverses.
* Only the source module `M` carries `[Module.Finite R M]` and `[Module.Projective R M]`; the target
  `N` and tensor factor `L` are arbitrary modules.  This avoids forcing irrelevant finiteness data
  on downstream callers.
* `Module.FiniteProjective.rTensorHomToHomRTensor_bijective` is an explicit-evidence companion for
  callers that already hold the reusable proposition `Module.FiniteProjective R M`; it avoids
  requiring a proof stage to rebuild local finite/projective instances.
* The chapter declaration keeps the original commutative-ring/additive-group specialization and
  old name as a deprecated source bridge.  New files should import the ReasLib leaf directly.

The proof is intentionally deferred at the statement stage.  The intended infrastructure is
`Module.Finite.exists_comp_eq_id_of_projective` plus transport of Mathlib's finite-free
`rTensorHomEquivHomRTensor` along the retract.

## Proof-unit manifest

| Declaration | File | Role |
|---|---|---|
| `rTensorHomToHomRTensor_bijective_of_finite_projective` | `stacks_project/Chap10/Lemma_10_78_9.lean` | Source-faithful commutative-ring/additive-group bridge, retained for compatibility while consumers migrate to the semiring owner. |
