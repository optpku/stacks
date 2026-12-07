# Lemma 15.15.7 API rationale

This file recalls the finite-free dual-annihilator API from
`ReasLib/LinearAlgebra/Dual/FiniteFree.lean`; it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `LinearMap.quotient_range_dual_eq_zero_of_injective_fin` | Preserves the source's `Fin`-indexed zero statement as a short specialization for coordinate modules. |
| `LinearMap.range_dualAnnihilator_eq_bot_of_injective` | Gives the strongest structural submodule equality at arbitrary finite-free generality. |
| `LinearMap.quotient_range_dual_subsingleton_of_injective` | Exposes the quotient as `Subsingleton`, the canonical structure-level consequence consumed by generic APIs. |
| `LinearMap.quotient_range_dual_eq_zero_of_injective` | Supplies the elementwise computational form without forcing callers to rewrite through `Subsingleton`. |

The layered equality, structure, and elementwise views avoid rebuilding a basis argument. No
basis or quotient representative is selected by the chapter.
