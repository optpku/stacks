# Proof debt: depth consequences of Cohen--Macaulayness

The dimension-free `WithBot` equalities are the canonical owners.  Natural
number specializations remain available for source arguments that have already
named the Krull dimension by `d`.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `Module.CohenMacaulay.nontrivial` | Extracts the nontrivial-ring consequence once, so later theorems need not carry a redundant instance input. | `:= sorry` |
| `Module.CohenMacaulay.moduleDepth_eq_ringKrullDim` | Dimension-free self-module equality in the ambient `WithBot ℕ∞` codomain. | `:= sorry` |
| `Module.moduleDepth_self_eq_ringKrullDim` | Natural-number specialization for an explicitly named dimension. | `:= sorry` |
| `Module.moduleDepth_pi_eq_ringKrullDim` | Natural-number equality for finite nonempty powers, matching source free-module arguments. | `:= sorry` |
| `Module.CohenMacaulay.moduleDepth_pi_eq_ringKrullDim` | Dimension-free finite-power companion; `Nonempty ι` excludes the zero module exactly where full depth would fail. | `:= sorry` |
| `Module.moduleDepth_le_ringKrullDim_of_nontrivial` | General upper bound for a nontrivial finite module, independent of Cohen--Macaulayness. | `:= sorry` |
| `Module.moduleDepth_eq_ringKrullDim_of_nontrivial_finite_free` | Full-depth finite-free consequence; freeness and finiteness stay as canonical class inputs. | `:= sorry` |
| `Module.maximalCohenMacaulay_of_moduleDepth_eq_ringKrullDim` | Natural-number constructor for the maximal Cohen--Macaulay predicate. | `:= sorry` |
| `Module.MaximalCohenMacaulay.of_moduleDepth_eq_ringKrullDim` | Canonical dimension-free constructor, avoiding an artificial natural-number dimension parameter. | `:= sorry` |

No basis, regular sequence, or support witness is selected by this API.  All
deferred content is proposition-valued depth and dimension comparison.

## Proof-unit manifest

1. `Module.CohenMacaulay.nontrivial` --
   `ReasLib/RingTheory/Depth/CohenMacaulay.lean`.
2. `Module.CohenMacaulay.moduleDepth_eq_ringKrullDim` -- same file.
3. `Module.moduleDepth_self_eq_ringKrullDim` -- same file.
4. `Module.moduleDepth_pi_eq_ringKrullDim` -- same file.
5. `Module.CohenMacaulay.moduleDepth_pi_eq_ringKrullDim` -- same file.
6. `Module.moduleDepth_le_ringKrullDim_of_nontrivial` -- same file.
7. `Module.moduleDepth_eq_ringKrullDim_of_nontrivial_finite_free` -- same file.
8. `Module.maximalCohenMacaulay_of_moduleDepth_eq_ringKrullDim` -- same file.
9. `Module.MaximalCohenMacaulay.of_moduleDepth_eq_ringKrullDim` -- same file.
