# Proof Debt: Numerical-Polynomial Degree

The remaining deferred declarations in `Degree.lean` are proposition-valued
degree theorems.  No structure, instance, function, or chosen witness is
constructed from them, so the outstanding obligations do not pollute concrete
reusable data.  The definitional normalization, monotonicity, eventual-equality
transport, and forgetful lemmas are fully proved in the owner.

## Exact manifest

| Declaration | Required mathematical content |
|---|---|
| Private `multichoose_sub_of_pos` helper for `IsNumericalPolynomial.degreeLT.multichoose_sub` | Construct the shifted Chu--Vandermonde/binomial-basis expansion when `1 < d` and `0 < e`, cancel its top coefficient, and truncate the resulting witness below `d - 1` (equivalently, prove and apply a representative-polynomial degree-reflection bridge).  The public theorem proves `e = 0` and `d ≤ 1` by eventual vanishing. |
| Private `of_eventually_nonneg_le_of_hasExpansion` helper for `IsNumericalPolynomial.degreeLT.of_eventually_nonneg_le` | For an explicit degree-`r` binomial expansion of the upper function, pass both numerical polynomials to rational representatives, use eventual nonnegativity and domination to compare their degrees, and reflect the bound back to `degreeLT`.  The public theorem proves the eventually-zero upper branch directly. |
