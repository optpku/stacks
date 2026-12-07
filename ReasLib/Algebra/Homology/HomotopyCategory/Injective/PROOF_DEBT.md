# Proof Debt: Functorial and Localizing Injective Resolutions

The `Injective` specialization and subdirectory keep every unresolved claim
proposition-valued. They do not choose a resolution functor, a shift
comparison, or a localization lift from proof debt.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `HomotopyCategory/Injective` | `HomotopyCategory.Plus.injective.IsTriangulated` instance | Closure of bounded-below termwise-injective complexes under the triangulated structure. |
| `HomotopyCategory/Injective` | `Injective.plus` | Extract bounded-below structure from the generic termwise owner. |
| `HomotopyCategory/Injective` | `Injective.term_injective` | Specialize generic term membership to `isInjective 𝒜`. |
| `HomotopyCategory/Injective` | `Injective.isKInjective` | Apply the bounded-below injective K-injectivity criterion. |
| `HomotopyCategory/Injective/Resolution` | `InjectiveResolutionChoice.homotopyObj_mem` | The quotient of a selected injective resolution belongs to the injective homotopy subcategory. |
| `HomotopyCategory/Injective/Resolution` | `Injective.exists_quasiIso` | Resolve a bounded-below homotopy representative termwise by injectives, then package the target in the canonical injective full subcategory. |
| `HomotopyCategory/Injective/Resolution` | `InjectiveResolutionChoice.exists_resolutionFunctor` | Functorially realize an objectwise injective-resolution choice. |
| `HomotopyCategory/Injective/Resolution` | `nonempty_injectiveResolutionChoice` | Obtain an objectwise choice from enough injectives. |
| `HomotopyCategory/Injective/Resolution` | `InjectiveResolutionFunctor.nonempty` | Obtain a functorial realization from enough injectives. |
| `HomotopyCategory/Injective/Resolution` | `InjectiveResolutionFunctor.existsUniqueIso` | Compatible uniqueness of functorial realizations. |
| `HomotopyCategory/Injective/Mathlib` | `fromInjectiveObject_mem` | The Mathlib injective-object model has termwise-injective image in `K⁺(𝒜)`. |
| `HomotopyCategory/Injective/Mathlib` | `fromInjectiveObject_map_bijective` | The canonical comparison is bijective on hom-sets. |
| `HomotopyCategory/Injective/Mathlib` | `nonempty_fromInjectiveObject_fullyFaithful` | Package the hom-set computation without exposing arbitrary preimages as public data. |
| `HomotopyCategory/Injective/Functor` | `InjectiveResolutionFunctor.exact` | A functorial resolution admits a triangulated shift comparison. |
| `HomotopyCategory/Injective/Localization` | `InjectiveResolutionFunctor.isInvertedBy` | Functorial resolutions invert bounded-below quasi-isomorphisms. |
| `HomotopyCategory/Injective/Localization` | `InjectiveResolutionFunctor.lift_isEquivalence_of_isLocalization` | Any localization factorization of a functorial resolution is an equivalence. |

`Functor.HasTriangulatedStructure` is an existential Prop, so consumers that
need a particular `CommShift ℤ` must explicitly unpack it in their own proof
scope. This prevents a noncanonical instance from leaking into typeclass
search.
