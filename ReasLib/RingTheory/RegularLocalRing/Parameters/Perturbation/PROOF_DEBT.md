# Proof debt: parameter perturbations

This manifest tracks the proposition-level laws and existence theorems deferred
in `ReasLib.RingTheory.RegularLocalRing.Parameters.Perturbation`.

| Declaration | Proof route | Status |
|---|---|---|
| `IsLocalRing.IsSystemOfParameters.stableUnderHeadPerturbation_iff` | Unfold the stability predicate. | `:= sorry` |
| `IsLocalRing.IsSystemOfParameters.headPerturbation_mem` | Use positivity of the exponent to place its maximal-ideal power inside the maximal ideal. | `:= sorry` |
| `IsLocalRing.IsSystemOfParameters.headPerturbation_coe` | Reduce the coercion of the explicit subtype constructor. | `:= sorry` |
| `IsLocalRing.IsSystemOfParameters.parameterIdeal_headPerturbation` | Unfold both generated ideals and rewrite the head coercion. | `:= sorry` |
| `IsLocalRing.IsSystemOfParameters.StableUnderHeadPerturbation.mono` | Use reverse monotonicity of ideal powers in the exponent. | `:= sorry` |
| `IsLocalRing.IsSystemOfParameters.StableUnderHeadPerturbation.isSystemOfParameters` | Rewrite the ideal-of-definition clause along the stable parameter-ideal equality. | `:= sorry` |
| `IsLocalRing.IsSystemOfParameters.StableUnderHeadPerturbation.length_eq` | Transport quotient length through `Submodule.quotEquivOfEq`. | `:= sorry` |
| `IsLocalRing.IsSystemOfParameters.exists_cons_mem_maximalIdeal_pow` | Lower dimension modulo the head, lift quotient parameters, and power the lifts without changing their generated radical. | `:= sorry` |
| `IsLocalRing.IsSystemOfParameters.exists_cons_mem_maximalIdeal_pow_of_pos` | Apply the preceding general completion theorem. | `:= sorry` |
| `IsLocalRing.IsSystemOfParameters.exists_cons_stable` | Choose a parameter tail, bound a maximal-ideal power by its parameter ideal, and use the local unit head-tail decomposition. | `:= sorry` |
| `IsLocalRing.IsSystemOfParameters.exists_cons_singleton_stable` | Specialize stable completion to a `Fin 1` tail and identify it with `![g]`. | `:= sorry` |

Data audit: `perturbedParameterIdeal` has an explicit span formula.
`headPerturbation` has the explicit carrier `(f : R) + h`; its only deferred
dependency is the `Prop` proof that this carrier belongs to the maximal ideal.
No perturbation, parameter family, or stability exponent is selected globally.
