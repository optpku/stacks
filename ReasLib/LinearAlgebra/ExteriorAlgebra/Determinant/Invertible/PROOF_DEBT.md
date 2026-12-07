# Proof Debt: Invertibility of Determinant Submodules

This manifest covers the reusable determinant-line owner for tag `0FJA`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `Module.Determinant.instInvertible` | Refine a finite-projective standard-open cover so that the module is free of constant rank; identify the determinant annihilator there with the top exterior power, hence a free rank-one module, and descend through `Module.Invertible.of_finiteLocallyFreeOfRank_one`. | Prop-valued instance law via `:= sorry` |

## Data audit

`Module.Determinant.submodule` and its inclusion are explicit lattice data owned by the imported
determinant basic leaf.  This file introduces no non-Prop choice: the only deferred unit is the
canonical `Module.Invertible` instance field.
