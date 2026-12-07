# Proof Debt: Properties of Regular Parameters

This leaf introduces no data, instances, or choices.  Its eight deferred units are
Prop-valued consequences of the explicit parameter-family API.

| Proof unit | Required mathematical content |
|---|---|
| `IsLocalRing.IsRegularSystemOfParameters.isRegularLocalRing` | Identify a regular system of parameters with a basis of the cotangent space and compare embedding dimension with Krull dimension. |
| `IsLocalRing.IsRegularSystemOfParameters.isRegular` | Apply the regular-local criterion to the ordered parameter family. |
| `IsLocalRing.IsRegularSystemOfParameters.isRegularLocalRing_quotient_parameterIdeal` | Use regularity of an initial parameter sequence and the dimension formula for its quotient. |
| `IsLocalRing.IsPartOfRegularSystemOfParameters.isRegular` | Restrict the regular sequence attached to a complete parameter system to its witnessed prefix. |
| `IsLocalRing.IsPartOfRegularSystemOfParameters.isRegularLocalRing_quotient_parameterIdeal` | Specialize the complete-system quotient theorem to the witnessed prefix. |
| `IsRegularLocalRing.exists_parameterIdeal_eq_of_quotient` | Lift a basis of the kernel on cotangent spaces, extend it to a regular parameter system, and identify its parameter ideal by the quotient dimension formula. |
| `IsRegularLocalRing.quotient_iff_exists_parameterIdeal` | Combine `exists_parameterIdeal_eq_of_quotient` with the quotient theorem for a partial regular parameter system. |
| `RingHom.exists_parameterIdeal_eq_ker_of_surjective` | Transport regularity across `RingHom.quotientKerEquivOfSurjective` and apply the quotient characterization to `RingHom.ker f`. |
