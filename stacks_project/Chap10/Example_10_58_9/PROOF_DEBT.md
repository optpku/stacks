# Example 10.58.9 integration memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `MvPolynomial.finrank_isNumericalPolynomial` | `reuse_existing` | The exact standard-polynomial Hilbert statement is promoted to the multivariate-polynomial ReasLib leaf; Chap10 is recall-only. |
| `IsNumericalPolynomial.comp` | `reuse_existing` | Postcomposition closure is already a generic numerical-polynomial API. |
| `AddAction.natInt` | `reuse_existing` | The standard grading shift action is shared by all integer-graded module arguments. |
| Constant/variable homogeneity helpers | `reuse_existing` | `MvPolynomial.mem_homogeneousSubmodule`, `isHomogeneous_X`, and `homogeneousSubmodule_zero` already expose these facts; downstream consumers call them directly. |
| Manual K0 dimension map and relation proof | `remove` | It duplicated the Grothendieck-group lift and introduced many local scalar/finite instances without a stable public abstraction. |
| `Submodule (MvPolynomial (Fin d) k) M` piece model | `remove` | It is semantically too strong; the standard graded-module pieces are `Submodule k M`. |

## API design reasons

- The polynomial ring is an algebra over `k`; degree-zero scalars act on each piece, while variables
  shift degree.  The carrier therefore follows the base-ring convention used by graded-module APIs.
  The ReasLib owner abstracts the variable index to `[Finite σ]`; the textbook `Fin d` is only a
  source-facing specialization.
- The owner exposes only the ambient finite-generation assumption and the pointwise degree index;
  no chosen degree-zero equivalence or K0 witness is forced on callers.  Its named `include` boundary
  preserves the polynomial module, grading, decomposition, and finite-generation hypotheses even
  though they are not syntactically visible in the finrank conclusion.
- Any future comparison from `finite (𝒜 0)` to `ℤ` should be promoted as a separate generic bridge,
  with its relation-preservation API documented independently of this example.

## Deferred obligations

The Hilbert-polynomial proof remains a single proposition-valued statement.  No concrete grading or
carrier data is hidden behind `sorry`.
