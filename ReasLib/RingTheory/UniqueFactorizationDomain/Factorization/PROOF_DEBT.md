# Proof Debt: Irreducible Factorizations

`HasIrreducibleFactorizations` is an explicit proposition-valued definition.  It contains no
selected factors or hidden witness data.  The only deferred content is the characterization below.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `UniqueFactorizationDomain/Factorization` | `UniqueFactorizationMonoid.iff_forall_irreducible_prime` | Use Mathlib's UFD irreducible/prime equivalence in one direction; in the other, turn each supplied irreducible factorization into a prime factorization and apply `UniqueFactorizationMonoid.of_exists_prime_factors`. |

