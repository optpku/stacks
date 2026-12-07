# Proof debt: exact associated primes under flat base change

This leaf intentionally contains one statement-first placeholder for the difficult Noetherian
direction of the flat-base-change formula.  The fixed-prime inclusion is proved in the owner, and
the union inclusion and equality are derived from these atomic directions.

| Declaration | Reason | Discharge route |
| --- | --- | --- |
| `associatedPrimesOfModule.BaseChange.Flat.tensor_subset_iUnion_quotient` | The existing proof is a long prime-filtration devissage specialized to the source name. | Rebuild from a reusable finite-witness reduction and prime-filtration theorem over the mapped quotient owner. |
