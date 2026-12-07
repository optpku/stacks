# Multivariate-polynomial Hilbert-function debt

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `MvPolynomial.finrank_isNumericalPolynomial` | `promote` | The standard-graded finite-module Hilbert statement is useful beyond the Example 10.58.9 facade and has a natural owner next to the multivariate-polynomial API. |
| `IsNumericalPolynomial` | `reuse_existing` | The numerical-polynomial predicate and composition API are already the shared polynomial infrastructure. |
| `Submodule k M` homogeneous pieces | `reuse_existing` | This is the canonical internal graded-module carrier; positive-degree polynomial scalars do not preserve a piece as an `S`-submodule. |

## API design reasons

- The namespace is `MvPolynomial`, so the short declaration name `finrank_isNumericalPolynomial`
  identifies the standard grading without a long chapter-specific prefix.
- The theorem keeps the finite variable type `σ`, the coefficient field, the module, and the
  integer-indexed grading as mathematical inputs.  The textbook `Fin d` presentation is a direct
  specialization.  It does not package a chosen generator set, K0 quotient lift, or dimension map:
  those are separate reusable owners.
- `ℳ : ℤ → Submodule k M` matches the internally graded-module model.  Replacing it by
  `Submodule (MvPolynomial σ k) M` would incorrectly require every homogeneous piece to be stable
  under positive-degree scalars.
- The natural-to-integer action is imported from `ReasLib.Algebra.Group.Action.NatInt`; no local
  instance or local notation is installed in this leaf.
- The declaration names and includes the polynomial module, scalar tower, graded action,
  decomposition, finite-generation, and variable-count inputs.  They do not occur syntactically in
  the finrank conclusion, so the explicit `include` boundary is necessary to prevent Lean from
  pruning them and silently overgeneralizing the theorem.
- The Chap10 file now recalls this declaration directly.  This keeps the source-facing label while
  making later Hilbert, K0, and polynomial examples depend on one theorem owner.

## Deferred obligations

The theorem body is statement-stage proof debt.  All carriers and grading data are explicit; no
existential witness or `Classical.choice` datum is introduced by this leaf.
