# Proof debt: Cohen--Macaulay self-modules

These declarations specialize general module theorems to the self-module
`R`.  They live in a dedicated leaf so chapter files do not repeatedly rebuild
the self-module instance and full-support identification.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `Module.CohenMacaulay.length_eq_ringKrullDim_of_maximal_chain_self` | Prime-chain length specialization for the ring viewed as its own Cohen--Macaulay module. | `:= sorry` |
| `Module.CohenMacaulay.ringKrullDim_eq_localizationAtPrime_add_quotient_self` | Localization-plus-quotient dimension formula at an explicit prime. | `:= sorry` |
| `Module.CohenMacaulay.localizationAtPrime_self` | Localization stability for the self-module, returning the canonical localized ring/module pair. | `:= sorry` |

The prime remains an explicit ideal with a prime instance; no choice of chain,
parameter system, or localization equivalence is published.

## Proof-unit manifest

1. `Module.CohenMacaulay.length_eq_ringKrullDim_of_maximal_chain_self` --
   `ReasLib/RingTheory/CohenMacaulay/Module/Self.lean`.
2. `Module.CohenMacaulay.ringKrullDim_eq_localizationAtPrime_add_quotient_self` -- same file.
3. `Module.CohenMacaulay.localizationAtPrime_self` -- same file.
