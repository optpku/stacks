# Proof Debt: Polynomial ACCP

The owner is proposition-valued and introduces no polynomial or factorization data.  Its proof
should compose the ACCP-to-`WfDvdMonoid` bridge for the base ring with Mathlib's canonical
`Polynomial.wfDvdMonoid` instance, then translate back using
`Ideal.setOf_isPrincipal_wellFoundedOn_gt`.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `UniqueFactorizationDomain/Polynomial` | `Ideal.polynomial_accp_of_accp` | Transport well-foundedness of principal ideals from `R` to `R[X]` through the canonical polynomial divisibility structure. |
