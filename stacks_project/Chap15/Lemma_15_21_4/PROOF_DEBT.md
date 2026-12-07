# Lemma 15.21.4 API rationale

This file is a tagged recall of the multivariable-polynomial spectrum-image owner and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `MvPolynomial.range_comap_quotient_eq_zeroLocus_iInf_eval` | Identifies the image by the exact infimum of evaluation ideals, keeping coordinate and split-root data explicit and avoiding stronger Noetherian or finite-type assumptions. |

The ideal containment remains a proposition argument rather than instance data. No image ideal or
prime witness is selected by the chapter.
