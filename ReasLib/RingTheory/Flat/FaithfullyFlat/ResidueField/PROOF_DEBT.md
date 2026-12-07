# Proof Debt: Faithful Flatness from Residue-Field Fibers

This leaf owns fiberwise detection results for `Module.FaithfullyFlat`. The
tensor/quotient comparison itself remains in
`Ideal.ResidueField.nontrivial_tensor_iff`, so the faithful-flatness owner does
not duplicate residue-field data.

## API design

| Declaration | Role and design reason | Assumption boundary |
| --- | --- | --- |
| `Module.FaithfullyFlat.iff_forall_nontrivial_tensor_residueField` | Uses maximal ideals for the smallest testing family familiar from faithful-flatness criteria. It returns an `iff`, allowing both detection and downstream fiber nontriviality. | `[Module.Flat R M]` is required because nonvanishing of fibers alone does not encode flatness; no finite-generation hypothesis is imposed. |
| `Module.FaithfullyFlat.iff_forall_nontrivial_tensor_primeResidueField` | Provides the prime-indexed form used naturally with `PrimeSpectrum` and support arguments. | Keeps the same minimal flat-module assumptions and uses canonical residue fields, with no selected maximal ideal above a prime. |
| `Module.FaithfullyFlat.tfae_nontrivial_tensor_residueField` | Preserves the complete Stacks `00HP` comparison as a `List.TFAE`, including tensor-faithfulness for arbitrary nontrivial modules and both prime and maximal fibers. | The tested module universe is `max u v`, matching tensor formation without restricting callers to the ring universe. |

The two binary criteria are intentionally separate from the four-way `TFAE`:
ordinary rewriting should not require list-index bookkeeping, while the full
source theorem remains available as one atomic statement.

## Proof-unit manifest

All theorem bodies below are statement-stage proof debt and are exactly
`:= sorry` in `ReasLib/RingTheory/Flat/FaithfullyFlat/ResidueField.lean`.

1. `Module.FaithfullyFlat.iff_forall_nontrivial_tensor_residueField`
2. `Module.FaithfullyFlat.iff_forall_nontrivial_tensor_primeResidueField`
3. `Module.FaithfullyFlat.tfae_nontrivial_tensor_residueField`
