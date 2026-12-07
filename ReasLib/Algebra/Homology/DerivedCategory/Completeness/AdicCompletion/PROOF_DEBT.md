# Proof Debt: Adic Completion

The source-facing comparison between ordinary adic completeness and derived completeness is owned
by `AdicCompletion.lean`.  Every deferred declaration below is a proposition.  The comparison map
itself is concrete: it is the universal derived-completion lift of the degree-zero map induced by
`AdicCompletion.of`; no map, module structure, or representative is manufactured by `sorry`.

| File | Declaration | Proof body | Status |
| --- | --- | --- | --- |
| `ReasLib/Algebra/Homology/DerivedCategory/Completeness/AdicCompletion.lean` | `ModuleCat.isDerivedCompleteWithRespectTo_of_isAdicComplete` | `:= sorry` | pending |
| `ReasLib/Algebra/Homology/DerivedCategory/Completeness/AdicCompletion.lean` | `ModuleCat.surjective_adicCompletion_of_isDerivedCompleteWithRespectTo` | `:= sorry` | pending |
| `ReasLib/Algebra/Homology/DerivedCategory/Completeness/AdicCompletion.lean` | `DerivedCategory.DerivedCompletion.Adic.target_isDerivedComplete` | `:= sorry` | pending |
| `ReasLib/Algebra/Homology/DerivedCategory/Completeness/AdicCompletion.lean` | `DerivedCategory.DerivedCompletion.Adic.comparison_isIso_of_finite_tensor_flat` | `:= sorry` | pending |
| `ReasLib/Algebra/Homology/DerivedCategory/Completeness/AdicCompletion.lean` | `DerivedCategory.DerivedCompletion.Adic.comparison_isIso_localizationAway_of_finite` | `:= sorry` | pending |
| `ReasLib/Algebra/Homology/DerivedCategory/Completeness/AdicCompletion.lean` | `DerivedCategory.DerivedCompletion.Adic.toDerivedCompletion_comp_comparison` | `:= sorry` | pending |
| `ReasLib/Algebra/Homology/DerivedCategory/Completeness/AdicCompletion/Hausdorff.lean` | `ModuleCat.isAdicComplete_iff_isDerivedCompleteWithRespectTo_and_isHausdorff` | `:= sorry` | pending |
| `ReasLib/Algebra/Homology/DerivedCategory/Completeness/AdicCompletion/Hausdorff.lean` | `ModuleCat.isAdicComplete_iff_isDerivedCompleteWithRespectTo_and_iInf_pow_smul_eq_bot` | `:= sorry` | pending |

The explicit multiplication tower, `AdicCompletion.of`, and
`DerivedCategory.DerivedCompletion.Adic.comparison` are concrete owners; they are not represented
by existential or choice placeholders.  The `091T` Hausdorff leaf introduces only the two
proposition-valued equivalences above; injectivity of the completion map and the converse
intersection criterion remain direct recalls of their canonical owners.
