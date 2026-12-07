# API rationale: exact associated primes under localization

The file separates the exact-annihilator source notion from Mathlib's radical-based owner.  The
localized module is intentionally viewed over the base ring in the set APIs, so consumers do not
need local scalar-tower aliases or chapter-specific notation.

| API | Design reason |
| --- | --- |
| `associatedPrimesOfModule_image_comap_eq_of_isLocalization` | Generic localization owner: contraction is stated for any `IsLocalization T A`, not only the canonical `Localization T`. |
| `associatedPrimesOfModule_localizedModule_eq_image_comap` | Canonical specialization used directly by the first clause of Tag `05BZ`. |
| `Ideal.IsAssociatedToModule.Localization.maximalIdeal_atPrime` | Fine-grained forward predicate API; it composes with exact-association lemmas without set unfolding. |
| `Ideal.IsAssociatedToModule.Localization.of_maximalIdeal_atPrime` | The finite-generation hypothesis belongs only to descent, making the asymmetric logical cost explicit. |
| `Ideal.IsAssociatedToModule.Localization.iff_maximalIdeal_atPrime` | Symmetric criterion for rewriting once finite generation is available. |
| `Ideal.IsAssociatedToModule.Localization.iff_of_isSMulRegular` | Predicate-level fixed-prime criterion; downstream exact-association proofs avoid set conversion. |
| `associatedPrimesOfModule.Localization.maximalIdeal_mem_atPrime` | Set-facing forward form for downstream membership and image arguments. |
| `associatedPrimesOfModule.Localization.mem_of_maximalIdeal_mem_atPrime` | Set-facing descent form, with finite generation local to the direction that needs it. |
| `associatedPrimesOfModule.Localization.mem_iff_maximalIdeal_mem_atPrime` | Set-facing rewrite theorem; avoids repeatedly passing through `mem_associatedPrimesOfModule_iff`. |
| `associatedPrimesOfModule.Localization.mem_localizedModule` | Fine-grained forward eliminator from membership plus the intrinsic survival condition. |
| `associatedPrimesOfModule.Localization.inter_disjoint_subset` | Uses the intrinsic survival condition `Disjoint S p`, independent of a chosen localization presentation. |
| `associatedPrimesOfModule.Localization.inter_range_subset` | Provides the spectrum-map image formulation needed by geometric consumers. |
| `associatedPrimesOfModule.Localization.inter_disjoint_eq` | Noetherian exact-annihilator equality in the intrinsic disjointness form. |
| `associatedPrimesOfModule.Localization.inter_range_eq` | Noetherian exact-annihilator equality in the contraction-image form. |
| `associatedPrimesOfModule.Localization.mem_localizedModule_iff` | Fixed-prime Noetherian criterion; avoids extensional manipulation of the set equality. |
| `associatedPrimesOfModule.Localization.mem_iff_of_isSMulRegular` | Pointwise criterion is the fine-grained eliminator for a fixed prime. |
| `associatedPrimesOfModule.Localization.eq_of_isSMulRegular` | Extensional set equality is the canonical statement of Tag `05C0`. |
| `associatedPrimes.Localization.inter_disjoint_eq` | Noetherian bridge to Mathlib's canonical radical-based owner, retaining the intrinsic condition. |
| `associatedPrimes.Localization.inter_range_eq` | Parallel spectrum-map formulation for Mathlib's owner. |
| `associatedPrimes.Localization.mem_localizedModule_iff` | Fixed-prime companion at Mathlib's canonical radical-based owner. |
| `associatedPrimes.Localization.eq_of_isSMulRegular` | Noetherian bridge for consumers already working entirely with `associatedPrimes`. |

All declarations are proposition-valued.  Their `sorryAx` debt is confined to proofs; no carrier,
map, localization datum, or chosen associated prime is hidden behind a placeholder.
