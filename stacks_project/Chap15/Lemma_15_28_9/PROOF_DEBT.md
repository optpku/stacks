# Lemma 15.28.9 API rationale

This file recalls the general homotopy-cofiber comparison and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `ChainComplex.homotopyCofiber.exists_homotopyEquiv_smul_mul` | Lives at chain-complex generality because the construction is not Koszul-specific, and keeps the connecting map and homotopy equivalence existential rather than choosing noncanonical data. |

The facade therefore imports one reusable homological theorem instead of exposing the internal
cofiber construction as a Koszul-only API.
