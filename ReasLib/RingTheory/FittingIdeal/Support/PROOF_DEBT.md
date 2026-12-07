# Proof Debt: support and the zeroth Fitting ideal

This leaf extracts Lemma 15.8.4 (8), tag `07ZA`, from
`stacks_project/Chap15/Lemma_15_8_4.lean`. It depends on the intrinsic Fitting
ideal owner and Mathlib's module-support API, with no chapter import.

## API rationale

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `Module.zeroLocus_fittingIdeal_zero_eq_support` | 5/5 | The conclusion identifies two canonical invariants of the same module, so `Module` is the stable namespace. The zero-locus-to-support direction matches the determinant criterion and rewrites geometric closed sets directly to the module support used by consumers. Only `Module.Finite R M` is required: finite presentation is irrelevant to this support equality and belongs in a separate leaf. |

The ring and module types remain implicit because the equality determines both;
the Fitting index is fixed mathematically at `0`. No local instance or notation
is introduced.

## Proof-unit manifest

| Declaration | File | Body | Reason for deferral |
| --- | --- | --- | --- |
| `Module.zeroLocus_fittingIdeal_zero_eq_support` | `ReasLib/RingTheory/FittingIdeal/Support.lean` | `:= sorry` | local determinant criterion identifying `V(Fit_0(M))` with `Supp(M)` |

The declaration is proposition-valued; this leaf introduces no concrete data.
