# Proof Debt: Kummer--Artin--Schreier Quotient Polynomials

This manifest covers the reusable quotient-polynomial owners for tags `09F2` and `09F3`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `KummerArtinSchreier.partialSum_zero` | Unfold the empty finite sum. | `:= sorry` proposition |
| `KummerArtinSchreier.partialSum_succ` | Apply the successor formula for a range sum. | `:= sorry` proposition |
| `KummerArtinSchreier.partialSum_add` | Split and reindex the geometric sum, then use `pow_add`. | `:= sorry` proposition |
| `KummerArtinSchreier.map_partialSum` | Commute a semiring homomorphism with the finite sum and powers. | `:= sorry` proposition |
| `KummerArtinSchreier.one_add_mulLaw` | Expand `mulLaw` and normalize distributivity. | `:= sorry` proposition |
| `KummerArtinSchreier.map_polynomial` | Map the finite product and use `map_partialSum`. | `:= sorry` proposition |
| `KummerArtinSchreier.polynomial_zero` | Unfold the empty product. | `:= sorry` proposition |
| `KummerArtinSchreier.polynomial_succ` | Apply the successor formula for a range product. | `:= sorry` proposition |
| `KummerArtinSchreier.polynomial_monic` | Combine monicity of the translated linear factors. | `:= sorry` proposition |
| `KummerArtinSchreier.polynomial_natDegree` | Add the degrees of the monic linear factors. | `:= sorry` proposition |
| `KummerArtinSchreier.one_sub_mul_partialSum` | Prove the finite geometric-series telescoping identity. | `:= sorry` proposition |
| `KummerArtinSchreier.one_sub_mul_partialSum_eq_pow` | Rewrite the telescoping identity and simplify. | `:= sorry` proposition |
| `KummerArtinSchreier.eval_polynomial_neg_partialSum` | Select the zero factor in the defining product. | `:= sorry` proposition |
| `KummerArtinSchreier.isRoot_polynomial_neg_partialSum` | Unfold `Polynomial.IsRoot` and use the evaluation theorem. | `:= sorry` proposition |
| `KummerArtinSchreier.HasShape.correctionCoeff_mem` | Project the membership component of `HasShape`. | `:= sorry` proposition |
| `KummerArtinSchreier.HasShape.eq` | Project the displayed equality from `HasShape`. | `:= sorry` proposition |
| `KummerArtinSchreier.HasShape.map` | Map the displayed equality and the principal-ideal witnesses. | `:= sorry` proposition |
| `KummerArtinSchreier.HasQuotientIdentity.eq` | Unfold `HasQuotientIdentity`. | `:= sorry` proposition |
| `KummerArtinSchreier.HasQuotientIdentity.map` | Map the quotient identity coefficientwise. | `:= sorry` proposition |
| `KummerArtinSchreier.HasQuotientIdentity.eq_polynomial` | Compare with the explicit product identity and cancel the regular scalar polynomial. | `:= sorry` proposition |
| `KummerArtinSchreier.HasQuotientIdentity.addFormula_mul` | Evaluate the quotient identity at the scaled law and use `one_add_mulLaw`, without cancellation. | `:= sorry` proposition |
| `KummerArtinSchreier.HasQuotientIdentity.addFormula_of_isRegular` | Cancel universally over the source ring, then base-change the resulting identity. | `:= sorry` proposition |
| `KummerArtinSchreier.IsQuotient.hasShape` | Project the first component of `IsQuotient`. | `:= sorry` proposition |
| `KummerArtinSchreier.IsQuotient.hasQuotientIdentity` | Project the second component of `IsQuotient`. | `:= sorry` proposition |
| `KummerArtinSchreier.IsQuotient.correctionCoeff_mem` | Apply the corresponding `HasShape` projection. | `:= sorry` proposition |
| `KummerArtinSchreier.IsQuotient.quotient_eq` | Apply the corresponding `HasQuotientIdentity` projection. | `:= sorry` proposition |
| `KummerArtinSchreier.IsQuotient.shape_eq` | Apply the displayed `HasShape` equality. | `:= sorry` proposition |
| `KummerArtinSchreier.IsQuotient.exists_shape` | Choose the canonical correction coefficients. | `:= sorry` existence proposition |
| `KummerArtinSchreier.IsQuotient.exists_coefficients` | Choose the canonical coefficients and combine all three projections. | `:= sorry` existence proposition |
| `KummerArtinSchreier.IsQuotient.aeval_sub_eq_sum` | Evaluate `shape_eq` and simplify the polynomial operations. | `:= sorry` proposition |
| `KummerArtinSchreier.IsQuotient.map` | Combine base change for shape and quotient identity. | `:= sorry` proposition |
| `KummerArtinSchreier.map_polynomial_quotient_eq` | Reduce `ζ` to `1` and use the prime-field product identity `X ^ p - X`. | `:= sorry` proposition |
| `KummerArtinSchreier.correctionCoeff_polynomial_mem` | Take interior coefficients of the quotient-map identity and identify the kernel ideal. | `:= sorry` proposition |
| `KummerArtinSchreier.IsQuotient.eq_polynomial` | Delegate to uniqueness for the quotient identity. | `:= sorry` proposition |
| `KummerArtinSchreier.IsQuotient.addFormula_of_isPrimitiveRoot` | Derive regularity of `1 - ζ` in a domain and apply the regular addition formula. | `:= sorry` proposition |
| `KummerArtinSchreier.polynomial_spec` | Prove the correction shape modulo `1 - ζ` and the explicit product quotient identity. | `:= sorry` proposition |
| `KummerArtinSchreier.addFormula` | Match factors of the explicit product using the partial-sum addition law. | `:= sorry` proposition |
| `KummerArtinSchreier.exists_of_isRoot` | Choose the canonical polynomial and apply `polynomial_spec`. | `:= sorry` existence proposition |
| `KummerArtinSchreier.isRoot_of_isPrimitiveRoot` | Use prime cyclotomic factorization and regularity to isolate the cyclotomic factor. | `:= sorry` proposition |
| `KummerArtinSchreier.exists_of_isPrimitiveRoot` | Derive regularity and the cyclotomic root relation in the domain, then use canonical existence. | `:= sorry` existence proposition |
| `KummerArtinSchreier.addFormula_of_isPrimitiveRoot` | Derive the cyclotomic root relation and apply the canonical addition theorem. | `:= sorry` proposition |
| `KummerArtinSchreier.RootEquation.quotient` | Project `RootEquation.isQuotient`. | `:= sorry` proposition |
| `KummerArtinSchreier.RootEquation.eval` | Project `RootEquation.eval_eq`. | `:= sorry` proposition |
| `KummerArtinSchreier.RootPresentation.quotient` | Project through `RootPresentation.toRootEquation`. | `:= sorry` proposition |
| `KummerArtinSchreier.RootPresentation.eval` | Project through `RootPresentation.toRootEquation`. | `:= sorry` proposition |
| `KummerArtinSchreier.RootPresentation.adjoin` | Project `RootPresentation.adjoin_eq_top`. | `:= sorry` proposition |

## Data audit

`mulLaw`, `partialSum`, `polynomial`, and `correctionCoeff` have explicit formulas.
`RootEquation` explicitly stores `ζ`, `P`, `ξ`, and `z`; `RootPresentation` extends it with only the
proposition-valued generation field.  `RootPresentation.ofEquation` is an explicit structure
constructor.  No carrier, map, polynomial, root, or generator is selected by `sorry`; the
bottom-of-file `#print axioms` commands audit these concrete owners.

