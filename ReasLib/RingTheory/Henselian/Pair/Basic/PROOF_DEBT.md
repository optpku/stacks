# Basic pair-Henselization properties: API design and proof debt

This leaf owns the three clauses of tag `0AGU` and the ideal-containment bridge needed to state
the quotient comparison on the canonical chosen Henselization.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `RingPairCat.toHenselization_flat` | 5/5 | Flatness belongs to the canonical unit ring hom, the weakest owner consumed by later descent and completion APIs. | `:= sorry` |
| `RingPairCat.henselizationIdeal_eq_map` | 5/5 | Identifies the categorical distinguished ideal with ordinary ideal extension, giving algebraic callers a direct rewrite rather than exposing full-subcategory internals. | `:= sorry` |
| `RingPairCat.ideal_pow_le_comap_toHenselization` | 5/5 | This is the exact proof argument required by `Ideal.quotientMap` at power `n`. Keeping it atomic avoids duplicating map/power monotonicity in every infinitesimal comparison. | `:= sorry` |
| `RingPairCat.quotientPowToHenselization_bijective` | 5/5 | Clause (3) is stated on Mathlib's canonical quotient map, so callers retain the actual comparison function without selecting an inverse equivalence. | `:= sorry` |

`X` and the coherent right-adjoint instance are the only structural inputs. The exponent `n` is
explicit mathematical data. No finite-generation, Noetherian, local, or nontriviality assumption
is added: these are intrinsic properties of pair Henselization.

## Exact proof-unit manifest

All declarations are in `ReasLib/RingTheory/Henselian/Pair/Basic.lean` and have bodies exactly
`:= sorry`.

1. `RingPairCat.toHenselization_flat` -- prove flatness of the universal etale-filtered map.
2. `RingPairCat.henselizationIdeal_eq_map` -- identify the distinguished ideal under the unit.
3. `RingPairCat.ideal_pow_le_comap_toHenselization` -- map the source ideal containment through
   powers.
4. `RingPairCat.quotientPowToHenselization_bijective` -- prove infinitesimal quotient invariance.
