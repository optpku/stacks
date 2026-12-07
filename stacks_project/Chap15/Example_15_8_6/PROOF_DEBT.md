# Example 15.8.6 API

| Checked API | Design reason |
|---|---|
| `FittingIdeal.quotientAtZero` | Gives the atomic normalization `Fit_0(R/I) = I`. |
| `FittingIdeal.quotientProdAtZero` | Records the product formula for the zeroth ideal directly, avoiding repeated use of the general direct-sum convolution theorem. |
| `FittingIdeal.quotientProdAtOne` | Records the first-degree sum formula separately because it is the second concrete computation used by the example. |

The quotient ideals are explicit inputs and all conclusions use the intrinsic Fitting owner.  The
source contains only tagged checks, hence no local proof debt, data, instance, or notation.
