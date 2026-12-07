# Proof Debt: Dedekind Ideal Factorization

`IdealFactorization.lean` introduces no chosen factors, localizations, or instances. Its three
data-independent owners are explicit `Prop` definitions; only theorem proofs remain deferred.

| Proof unit | Required mathematical content |
|---|---|
| `Ideal.IsPrimeFactorization.ne_bot_of_mem` | Project nonzeroness from the membership clause of `Ideal.IsPrimeFactorization`. |
| `Ideal.IsPrimeFactorization.isPrime_of_mem` | Project primality from the membership clause of `Ideal.IsPrimeFactorization`. |
| `Ideal.IsPrimeFactorization.prod_eq` | Project the product equality from `Ideal.IsPrimeFactorization`. |
| `Ideal.IsPrimeFactorization.singleton` | Compute the singleton multiset product and retain the nonzero-prime hypothesis. |
| `Ideal.IsPrimeFactorization.exists_le_of_le_prime` | Rewrite the ideal containment by the recorded product and apply primeness to a finite product. |
| `Ideal.HasUniquePrimeFactorization.exists_factorization` | Eliminate `∃!` to expose the existence of a factorization for a nonzero ideal. |
| `Ideal.HasUniquePrimeFactorization.unique` | Apply the uniqueness component of `∃!` to two factorizations of the same nonzero ideal. |
| `IsDedekindDomain.isPrimeFactorization_normalizedFactors` | Combine `UniqueFactorizationMonoid.prime_of_normalized_factor`, `Ideal.prime_iff_isPrime`, and `Ideal.prod_normalizedFactors_eq_self`. |
| `IsDedekindDomain.hasUniquePrimeFactorization` | Use the unique-factorization-monoid structure on ideals of a Dedekind domain and identify associated ideals with equal ideals. |
| `IsDedekindDomain.byFactorization` | Combine the canonical domain instance with `IsDedekindDomain.hasUniquePrimeFactorization`. |
| `isDedekindDomain_iff_isDedekindDomainByFactorization` | Prove the converse by deriving invertibility of every nonzero ideal from its unique prime factorization, then use `isDedekindDomain_iff_isDedekindDomainInv`. |
| `isDedekindDomainByFactorization_iff` | Transport the preceding bridge across Mathlib's Noetherian, dimension-`≤ 1`, and integral-closedness characterization. |
| `IsDedekindDomainByFactorization.iff_localizationAtMaximal` | Relate the canonical Dedekind owner to the source's nonzero-maximal-localization DVR criterion. |
| `IsDedekindDomainByFactorization.isDomain` | Project the domain clause from the factorization formulation. |
| `IsDedekindDomainByFactorization.hasUniquePrimeFactorization` | Project the unique-factorization clause from the factorization formulation. |
| `IsDedekindDomainByFactorization.isNoetherianRing` | Project Noetherianity through `isDedekindDomainByFactorization_iff`. |
| `IsDedekindDomainByFactorization.dimensionLEOne` | Project the dimension bound through `isDedekindDomainByFactorization_iff`. |
| `IsDedekindDomainByFactorization.isIntegrallyClosed` | Project integral closedness through `isDedekindDomainByFactorization_iff`. |
| `isDedekindDomainByFactorization_iff_isDedekindDomainDvr` | Transport through Mathlib's equivalence between `IsDedekindDomain` and `IsDedekindDomainDvr` under the ambient domain instance. |
