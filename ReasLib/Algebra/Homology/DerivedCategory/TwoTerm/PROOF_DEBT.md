# Proof Debt: Two-Term Derived-Category API

Every row below corresponds to one theorem whose body is `:= sorry`.  The explicit complexes,
morphisms, scalar-factorization predicates, and cone constructions are defined in Lean; none is
selected by a whole-declaration placeholder.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `TwoTerm/ProjectiveCriterion` | `cohomology_projective_iff_extOne_vanishes` | Use the truncation triangle and projective-amplitude recognition to identify degree-one Ext vanishing with `H⁻¹ = 0` and projectivity of `H⁰`. |
| `TwoTerm/ProjectiveCriterion` | `cohomology_projective_iff_extOneFunctor_isZero` | Convert pointwise degree-one Ext vanishing to the zero additive functor criterion. |
| `TwoTerm/ProjectiveCriterion` | `cohomology_projective_extOne_tfae_of_noetherian` | Prove finite modules detect the coherent Ext-one functor under the two cohomology-finiteness hypotheses. |
| `TwoTerm/Representative` | `IsTwoTermRepresentative.exists_free` | Truncate a bounded-above free resolution at degree `-1`. |
| `TwoTerm/Representative` | `IsTwoTermRepresentative.exists_finiteFree` | Use a Noetherian finite-free pseudo-coherent model and control its boundary term. |
| `TwoTerm/Representative` | `IsTwoTermRepresentative.extension_truncGE` | Compare termwise scalar extension with the derived extension truncated in degrees `≥ -1`, using flatness in degree zero. |
| `TwoTerm/MorphismRepresentative` | `negTwo_add_two_eq_zero` | Normalize the integer degree identity. |
| `TwoTerm/MorphismRepresentative` | `negThree_add_one_eq_negTwo` | Normalize the predecessor degree identity. |
| `TwoTerm/MorphismRepresentative` | `negTwoProjection_cocycle` | Use strict support below degree `-2` to make the incoming differential zero. |
| `TwoTerm/MorphismRepresentative` | `comparison_bijective` | Establish full faithfulness of localization for the bounded source/projective endpoint and bounded-below target. |
| `TwoTerm/MorphismRepresentative` | `extOne_precomposition_eq_zero_iff` | Translate universal Ext-one precomposition vanishing into the displayed homotopy correction. |
| `TwoTerm/MorphismRepresentative` | `exists_representative_with_negTwo` | Correct a cochain representative by a null-homotopy so its degree-`-2` component is prescribed. |
| `TwoTerm/MorphismRepresentative` | `representatives_homotopic` | Extract and normalize the three relevant components of a homotopy between equal derived morphisms. |
| `TwoTerm/ExtAnnihilation` | `twoTermExtOneAnnihilatedByIdeal_iff` | Identify the module scalar action on Ext with composition by the shifted single-complex scalar map. |
| `TwoTerm/ExtAnnihilation` | `twoTermExtOneAnnihilatedByIdealOnFiniteModules_iff` | Restrict the same scalar-action formula to finite test modules. |
| `TwoTerm/ExtAnnihilation` | `two_term_ext1_annihilated_tfae` | Combine a free representative with the morphism-representative Ext criterion and homotopy transport. |
| `TwoTerm/ExtAnnihilation` | `two_term_ext1_annihilated_tfae_of_isNoetherianRing` | Add finite-test and finite-representative conditions using Noetherian finiteness. |
| `TwoTerm/ExtAnnihilation` | `twoTermExtOneAnnihilatedByIdeal_of_h0_iso_of_hneg1_epi` | Transfer annihilation along the morphism using Ext naturality and two-term cancellation. |
| `TwoTerm/ExtAnnihilation/BaseChange` | `TwoTermExtAnnihilation.extension_tfae` | Extend a free representative and its ideal factorizations, then apply the core three-condition TFAE. |
| `TwoTerm/ScalarAnnihilation` | `DerivedCategory.TwoTerm.endomorphism_eq_zero_of_comp_eq_zero` | Use truncation triangles and t-structure orthogonality to detect an endomorphism from `H⁻¹` and `H⁰`. |
| `TwoTerm/ScalarAnnihilation` | `DerivedCategory.TwoTerm.smul_id_eq_zero_of_homology` | Reduce scalar transfer to the generic endomorphism cancellation theorem by bilinearity. |
| `TwoTerm/IdealPowerProjectivity` | `two_term_ideal_power_projectivity_tfae` | Combine the truncation triangle with the Ext characterization of ideal-projective modules. |
| `TwoTerm/IdealPowerProjectivity` | `two_term_ideal_power_projectivity_tfae_of_isNoetherianRing` | Add finite-test, ideal-power torsion, and finite basic-open localization criteria. |
| `TwoTerm/Composition` | `DerivedCategory.TwoTerm.comp_eq_zero_of_homologyMap_eq_zero` | Factor through opposite t-structure truncations and apply orthogonality. |
| `TwoTerm/Determinant` | `TwoTermDeterminant.matrix_det_smul_id_eq_zero` | Build the adjugate null-homotopy on the matrix cone and transport it through the derived isomorphism. |
| `TwoTerm/Determinant` | `TwoTermDeterminant.endomorphism_det_smul_id_eq_zero` | Choose a finite basis, reduce to the matrix theorem, and use determinant and cone invariance. |

## Data audit

- `IsTwoTermRepresentative`, the Ext-annihilation/factorization predicates, `endomorphismCone`, and
  `matrixCone` have explicit carriers and formulas.
- `negTwoCocycleToShift` and `negTwoProjection` are explicit composites. Their current axiom print
  may contain `sorryAx` only through the two integer identities and the cocycle proof listed above;
  no map component is supplied by an independent placeholder.
- The determinant cones are direct mapping-cone abbreviations and carry no selected witness.
