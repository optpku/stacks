# Proof Debt: Euler Classes of Finite-Projective Complexes

This manifest covers the concrete complex-level Euler-class API for tag `0AFY`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `CochainComplex.eulerCharacteristic_eq_sum_Icc` | Use strict support bounds to restrict the `finsum` defining the Euler class to `Finset.Icc`. | `:= sorry` computation proposition |
| `CochainComplex.eulerCharacteristic_shift` | Expand over finite intervals, reindex by translation on `ℤ`, and simplify `Int.negOnePow`. | `:= sorry` computation proposition |
| `CochainComplex.eulerCharacteristic_eq_zero_of_acyclic` | Telescope the bounded alternating sum using the exact boundary-cycle-term rows and the defining projective K₀ relations. | `:= sorry` proposition |
| `CochainComplex.eulerCharacteristic_add_of_mappingCone` | Expand the mapping cone termwise, use the projective K₀ product relation, and reindex the shifted component. | `:= sorry` proposition |
| `CochainComplex.eulerCharacteristic_eq_of_quasiIso` | Use acyclicity of the quasi-isomorphism cone together with mapping-cone additivity and acyclic vanishing. | `:= sorry` proposition |

## Data audit

`CochainComplex.eulerCharacteristic` is the explicit finite-support sum of the degreewise
finite-projective K₀ classes with `Int.negOnePow` coefficients.  It chooses no representative or
bound, and its `#print axioms` audit concerns only the imported quotient construction; all local
debt is proposition-valued computation or invariance.
