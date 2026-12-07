# Proof Debt: Prime-Localized Module Properties

`AtPrime.lean` introduces no data, notation, or instances. Its deferred theorems package
Mathlib's local-global localization results into direct `iff` and `List.TFAE` interfaces.

| Proof unit | Required mathematical content |
|---|---|
| `LocalizedModule.AtPrime.eq_zero_iff_forall_prime` | Map zero forward; for the converse, specialize the prime hypothesis to maximal ideals and apply `Module.eq_zero_of_localization_maximal`. |
| `LocalizedModule.AtPrime.eq_zero_iff_forall_maximal` | Map zero forward and apply `Module.eq_zero_of_localization_maximal` backward. |
| `LocalizedModule.AtPrime.eq_zero_tfae` | Combine the two element-vanishing iff declarations in the order global, prime, maximal. |
| `LocalizedModule.AtPrime.subsingleton_iff_forall_prime` | Localize a subsingleton module; conversely specialize to maximal ideals and apply `Module.subsingleton_of_localization_maximal`. |
| `LocalizedModule.AtPrime.subsingleton_iff_forall_maximal` | Localize a subsingleton module and apply `Module.subsingleton_of_localization_maximal` backward. |
| `LocalizedModule.AtPrime.subsingleton_tfae` | Combine the two subsingleton iff declarations in the order global, prime, maximal. |
| `LocalizedModule.AtPrime.exact_iff_forall_prime` | Use `LocalizedModule.map_exact`; conversely specialize to maximal ideals and apply `exact_of_localized_maximal`. |
| `LocalizedModule.AtPrime.exact_iff_forall_maximal` | Use `LocalizedModule.map_exact` and `exact_of_localized_maximal`. |
| `LocalizedModule.AtPrime.exact_tfae` | Combine the two exactness iff declarations in the order global, prime, maximal. |
| `LocalizedModule.AtPrime.injective_iff_forall_prime` | Use `LocalizedModule.map_injective`; conversely specialize to maximal ideals and apply `injective_of_localized_maximal`. |
| `LocalizedModule.AtPrime.injective_iff_forall_maximal` | Use `LocalizedModule.map_injective` and `injective_of_localized_maximal`. |
| `LocalizedModule.AtPrime.injective_tfae` | Combine the two injectivity iff declarations in the order global, prime, maximal. |
| `LocalizedModule.AtPrime.surjective_iff_forall_prime` | Use `LocalizedModule.map_surjective`; conversely specialize to maximal ideals and apply `surjective_of_localized_maximal`. |
| `LocalizedModule.AtPrime.surjective_iff_forall_maximal` | Use `LocalizedModule.map_surjective` and `surjective_of_localized_maximal`. |
| `LocalizedModule.AtPrime.surjective_tfae` | Combine the two surjectivity iff declarations in the order global, prime, maximal. |
| `LocalizedModule.AtPrime.bijective_iff_forall_prime` | Combine the injective and surjective iff declarations for all prime ideals. |
| `LocalizedModule.AtPrime.bijective_iff_forall_maximal` | Combine the injective and surjective iff declarations for all maximal ideals. |
| `LocalizedModule.AtPrime.bijective_tfae` | Combine the two bijectivity iff declarations in the order global, prime, maximal. |
| `element_zero_localization_tfae` | Compatibility bridge to `LocalizedModule.AtPrime.eq_zero_tfae` for existing consumers. |
| `module_zero_localization_tfae` | Compatibility bridge to `LocalizedModule.AtPrime.subsingleton_tfae` for existing consumers. |
| `injective_localization_tfae` | Compatibility bridge to `LocalizedModule.AtPrime.injective_tfae` for existing consumers. |
| `surjective_localization_tfae` | Compatibility bridge to `LocalizedModule.AtPrime.surjective_tfae` for existing consumers. |
| `bijective_localization_tfae` | Compatibility bridge to `LocalizedModule.AtPrime.bijective_tfae` for existing consumers. |
