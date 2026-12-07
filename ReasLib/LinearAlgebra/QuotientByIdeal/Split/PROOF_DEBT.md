# Proof Debt: Split Maps Detected Modulo Ideal Powers

This leaf introduces no data, instances, or choices.  Its three deferred units
are Prop-valued consequences of explicit quotient maps and retractions.

| Proof unit | Required mathematical content |
|---|---|
| `LinearMap.QuotientByIdeal.ker_le_smul_of_retraction` | Apply the displayed retraction to a kernel element and identify vanishing of its quotient class with membership in `I • ⊤`. |
| `LinearMap.QuotientByIdeal.injective_of_frequently_split` | Put the kernel in cofinally many `I ^ n N`, hence in every power, and apply the Krull intersection theorem for finite modules. |
| `LinearMap.QuotientByIdeal.exists_retraction_of_frequently_split` | Use the preceding injectivity result and kill the finite Ext/cokernel obstruction with cofinally many split reductions and the Krull intersection theorem. |
