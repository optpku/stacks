# Proof Debt: Prime-Localization Support

The owner exposes canonical localization data and fraction-ring comparisons for prime
localizations. Deferred obligations are proposition-valued compatibility, scalar-tower, and
surjectivity facts only. No localization carrier, map, or fraction-field equivalence is hidden
behind a choice.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `AtPrime/Map` | `Localization.AtPrime.map_apply_algebraMap` | Evaluate `IsLocalization.map` on a source generator. |
| `AtPrime/Map` | `Localization.AtPrime.map_surjective_of_surjective` | Apply the canonical localization-surjectivity criterion to a surjective ring map. |
| `AtPrime/Map` | `AlgHom.Localization.AtPrime.map_commutes` | Transport the base `R`-scalar through the `R`-algebra map. |
| `AtPrime/Map` | `AlgHom.Localization.AtPrime.map_apply_algebraMap` | Evaluate the algebra-map bridge on a source generator. |
| `AtPrime/Map` | `AlgHom.Localization.AtPrime.map_surjective_of_surjective` | Reuse ring-map surjectivity for the canonical algebra map. |
| `AtPrime/FractionRing` | `Localization.AtPrime.fractionRingAlgEquivOver` | Extend the supplied tower `R → A → K` through the prime localization, reuse the standard `R → Aₚ → FractionRing Aₚ` tower, then restrict the existing prime-localized fraction-ring comparison. |
| `AtPrime/FinitePresentation` | `AlgHom.Localization.AtPrime.kernel_subsingleton_of_quotientMap_bijective` | Combine the prime-localized kernel comparison, exactness after quotienting, flatness, and Nakayama. |
| `AtPrime/FinitePresentation` | `AlgHom.Localization.AtPrime.exists_notMem_awayMap_bijective_of_quotientMap_bijective` | Apply finite support to the vanishing localized kernel and combine it with localized surjectivity. |
