# Proof Debt: Simplicity of Centralizers

This file already contains proof scripts for the public theorems. The remaining
holes are confined to two private tensor-action calculations.

## Public API design

| Declaration | Role and design reason | Status |
| --- | --- | --- |
| `Subalgebra.isSimpleRing_centralizer` | States simplicity of the centralizer of a simple subalgebra in a finite central simple algebra. It remains an explicit theorem rather than a global instance, avoiding recursive instance search through nested centralizers and letting callers install it only where needed. | Public proof is present; it depends on the private tensor-action debt below. |
| `Subalgebra.finrank_centralizer` | Exposes the numerical double-centralizer formula separately from simplicity, so dimension arguments do not need to reconstruct the simple-module model. | Public proof is present; it shares the same private infrastructure. |

The centralizer `C` is a local notation only. No alternate centralizer datum,
simple module, basis, or algebra equivalence is exported; those witnesses stay
inside the proofs.

## Remaining proof units

The following private proof scripts still contain `sorry` in
`ReasLib/Algebra/CentralSimple/Centralizer/Simplicity.lean`.

1. `Subalgebra.tensor_product_tmul_smul_apply` -- evaluate the explicit tensor-product action on a pure tensor.
2. `Subalgebra.tensor_linear_endomorphism_centralizes_subalgebra` -- finish the last double-centralizer multiplication calculation showing the recovered element commutes with `B`.

These are legacy refinement-stage holes, not concrete-data placeholders.
