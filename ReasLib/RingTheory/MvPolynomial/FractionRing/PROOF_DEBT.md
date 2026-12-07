# Proof Debt: Multivariate Fraction-Field Base Change

This leaf fixes all non-Prop maps and equivalences concretely.  Only their
inverse laws, scalar compatibility, and numerator computation remain deferred.

| Proof unit | Required mathematical content |
|---|---|
| `MvPolynomial.FractionRing.baseChangeBackward_injective` | Apply the forward fraction-field map and compare polynomial numerators after coefficient extension. |
| `MvPolynomial.FractionRing.baseChangeInverse_comp_forward` | Use `IsFractionRing.ringHom_ext` on `MvPolynomial σ R` and the backward/forward numerator computation. |
| `MvPolynomial.FractionRing.baseChangeForward_comp_inverse` | Use `IsFractionRing.ringHom_ext` on `MvPolynomial σ K` and the coefficient and variable computation rules for `MvPolynomial.eval₂Hom`. |
| `MvPolynomial.FractionRing.baseChangeForward_commutes` | Reduce the original scalar map to a constant polynomial and use `IsLocalization.map_eq`. |
| `MvPolynomial.FractionRing.baseChangeAlgEquiv_algebraMap` | Unfold the concrete forward map once and apply `IsLocalization.map_eq`. |
