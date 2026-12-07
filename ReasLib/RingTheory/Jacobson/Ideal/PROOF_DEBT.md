# Proof Debt: Jacobson Ideals

`Ideal.lean` introduces no data or instances. Its deferred theorems expose the existing
Jacobson-radical characterization and package quotient-unit reflection without requiring callers
to install a local `IsLocalHom` instance.

| Proof unit | Required mathematical content |
|---|---|
| `Ideal.le_jacobson_bot_iff_isUnit_one_add` | Apply `Ideal.mem_jacobson_bot`; for the converse, test the unit hypothesis on `f * y ∈ I`. |
| `Ideal.le_ringJacobson_iff_isUnit_one_add` | Transport the ideal-level criterion across `Ideal.jacobson_bot`. |
| `Ideal.isUnit_quotient_mk_iff_of_le_jacobson_bot` | Lift a quotient inverse, use the Jacobson criterion on the resulting error term, and combine the lifted product unit with divisibility; the reverse direction maps a unit through `Ideal.Quotient.mk I`. |
| `Ideal.isUnit_of_quotient_mk_of_le_ringJacobson` | Rewrite `Ring.jacobson R` as `Ideal.jacobson ⊥` and take the forward implication of the quotient-unit iff. |
| `ideal_le_ring_jacobson_iff_isUnit_one_add` | Compatibility bridge to `Ideal.le_ringJacobson_iff_isUnit_one_add` for existing consumers. |
