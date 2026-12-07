# Proof Debt: Module-Valued Hom Complexes

The module-valued Hom complex, scalar-extension functor, comparison morphisms, and pushout ring
maps are explicit data.  The units below defer only support, finiteness, flatness, or invertibility
propositions.

## Differential API design

| API | Design reason |
|---|---|
| `Cochain.postDifferential` | Names target postcomposition as an independent homogeneous cochain operation, before any module enrichment. |
| `Cochain.preDifferential` | Names source precomposition independently; the degree transport and sign can then be audited separately from postcomposition. |
| `Cochain.postDifferential_add` | Supplies the additive law needed to bundle or distribute the target contribution. |
| `Cochain.preDifferential_add` | Symmetric additive law for the source contribution. |
| `δ_eq_post_add_pre` | Canonical two-part decomposition of the Hom-complex differential, reused by the three-term module formulas of Equations 15.72.6.1 and 15.72.6.2. |

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `HomComplex/Differential` | `Cochain.postDifferential_add`, `Cochain.preDifferential_add`, `δ_eq_post_add_pre` | Expand composition of homogeneous cochains, use preadditivity, and identify the two summands with Mathlib's signed Hom-complex differential. |
| `HomComplex/Module` | `Cochain.postDifferential_smul`, `Cochain.preDifferential_smul`, `moduleDifferential_apply`, `moduleDifferential_eq_post_add_pre`, `moduleDifferential_comp`, `moduleComplex_X`, `moduleComplex_d` | Verify the scalar laws for the two explicit linear maps, identify the enriched differential and complex components, and prove consecutive differentials compose to zero. |
| `HomComplex/Module` | `cochainToFamily_familyToCochain`, `familyToCochain_cochainToFamily`, `familyToCochain_add`, `familyToCochain_smul`, `familyLinearEquiv_apply_v`, `familyLinearEquiv_symm_apply` | Prove the explicit assembly and projection operations are inverse linear maps and compute the resulting equivalence on homogeneous components. |
| `HomComplex/Module` | `degreeIso_hom_proj`, `proj_apply` | Compute the projection maps of the explicit product decomposition of a Hom-complex degree. |
| `HomComplex/Module` | `cochainOfHom_closed`, `closedHom_val`, `map_f`, `map_f_apply`, `map_f_apply_v`, `map_id`, `map_comp` | Show a cochain map is a closed degree-zero enriched morphism and verify the component, identity, and composition formulas used by the explicit Hom-complex bifunctor. No deferred field chooses the complex, projection, or map. |
| `HomComplex/FiniteWindow` | `degreeFamily_isZero_of_source`, `degreeFamily_isZero_of_target`, `degreeFamily_isZero_outside_Icc`, `degreeIsoIcc_hom_π`, `degreeIsoIcc_inv_proj` | Detect zero Hom factors from either endpoint, reduce support to `a - n ≤ p ≤ b`, and compute the two projections of the explicit product-support isomorphism. |
| `HomComplex/Bounded` | `isStrictlyLE`, `isStrictlyGE`, `minus`, `plus`, `bounded` | Use the degreewise product formula for the Hom complex: outside the difference of the two support intervals every factor is zero, and the three bundled bounds follow from the two sharp cutoff formulas. |
| `HomComplex/Relative` | `isTermwiseFlatAlong`, `isTermwiseFlatOver`, `isTermwiseFinitePresentation` | Restrict each Hom degree to its finite support window; finite projectivity of the source terms identifies every factor with a direct summand of finitely many target terms, preserving relative flatness and finite presentation. |
| `HomComplex/ScalarExtension` | `ScalarExtension.internalHomComparison_isIso` | Prove the lax-monoidal internal-Hom comparison is an isomorphism on the finite support window. The module-valued `comparison_isIso` is now inferred from this root through the two concrete module-complex isomorphisms; all explicit-`IsIso` packaging laws are definitional, and `plus` delegates to the generic support-preservation theorem. |
| `HomComplex/ScalarExtension/Pushout` | `Pushout.isTermwiseFlatOver` | Combine the generic pushout cancellation with base change of flat modules and the relative-flat Hom-complex theorem. |
| `HomComplex/ScalarExtension/Pushout/Tensor` | `Pushout.Tensor.plus`, `Pushout.Tensor.isTermwiseFlatOver` | Specialize the generic scalar-extension support and pushout-flatness results to `A ⊗[R] R'` using the canonical right tensor-algebra structure. |
