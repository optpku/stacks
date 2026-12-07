# Proof Debt: Two-Term Linear Maps

The non-`Prop` maps and equivalences in this owner are explicit quotient constructions. Their
axiom audits may report `sorryAx` only through the proof conditions and inverse laws listed below;
no representative is selected from a surjectivity proof.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `LinearMap/TwoTerm` | `endomorphism_apply`, `endomorphism_sq` | Compute the block endomorphism `(a, b) ↦ (0, ρ a)` and its square. |
| `LinearMap/TwoTerm/Quotient` | `cokernelProjection_apply`, `range_le_ker_cokernelProjection`, `exact_endomorphism_cokernelProjection`, `cokernelProjection_surjective`, `cokernelForward_mk`, `range_le_ker_cokernelInrMap`, `cokernelInverse_mk`, `cokernelForward_comp_inverse`, `cokernelInverse_comp_forward`, `cokernelEquiv_mk`, `cokernelEquiv_symm_apply_mk` | Descend the explicit forward and inverse maps through the two relevant quotients and prove that they identify the cokernel with `F₁ × (F₀ / range ρ)`. |
