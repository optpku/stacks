# Proof Debt: Numerical-Polynomial Closure

All concrete expansion predicates and the transport, additive-homomorphism,
zero, negation, and subtraction glue are fully proved.  The sole deferred
declaration is proposition-valued; no coefficient family or function is
chosen from it.

| Declaration | Required mathematical content |
|---|---|
| `IsNumericalPolynomial.add` | Extend two finite binomial-basis coefficient families to a common length, add them pointwise, and identify the resulting finite sum with the pointwise sum of the two functions. |
