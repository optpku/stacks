# Proof Debt: Noetherian Intermediate Algebras

| Proof unit | Required mathematical content |
| --- | --- |
| `Subalgebra.exists_nonzero_base_mem_ideal` | Use algebraicity of `R → L` and the nonzero ideal contraction criterion to extract a nonzero `x : R` whose image lies in the ideal. |
| `Subalgebra.isFiniteLength_quotient_span_base_scalar` | Apply the finite-length owner for `QuotSMulTop` to `A.toSubmodule`, then transport across the principal-quotient linear equivalence. |
| `Subalgebra.moduleFinite_quotient_of_ne_bot` | First derive algebraicity over `R` from the finite fraction-field extension, then choose a nonzero base scalar in the ideal with `exists_nonzero_base_mem_ideal`, use `isFiniteLength_quotient_span_base_scalar` for the principal quotient, and descend finite generation along the quotient map. |
| `Subalgebra.isNoetherianRing_of_dimLEOne` | Use the finite-dimensional fraction-field lattice and finite-length principal quotients to prove finite generation of every ideal of the intermediate subalgebra. |
| `Subalgebra.isNoetherianRing_of_ringKrullDim_eq_one` | Derive `Ring.KrullDimLE 1 R` from the explicit equality and apply the canonical instance. |
