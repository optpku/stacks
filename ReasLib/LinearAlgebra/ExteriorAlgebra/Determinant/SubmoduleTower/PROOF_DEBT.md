# Proof Debt: Determinants of Submodule Towers

This manifest covers the quotient-row and determinant-coherence owners for tag `0FJD`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `Module.Projective.of_submodule_quotient` | Split the quotient map using projectivity, identify the middle module with the product of the submodule and quotient, and transport the product projective instance. | `:= sorry` proposition |
| `Submodule.Tower.exact_inclusion_mkQ` | Specialize `Submodule.exact_subtype_mkQ` to `K.submoduleOf L` and identify its subtype with the nested-submodule inclusion. | `:= sorry` proposition |
| `Submodule.Tower.submoduleOf_le_comap_subtype` | Unfold `submoduleOf` and `comap` membership and project the subtype witness. | `:= sorry` order proposition |
| `Submodule.Tower.le_comap_id` | Simplify membership in the identity comap and apply `hKL`. | `:= sorry` order proposition |
| `Submodule.Tower.quotientInclusion_mkQ` | Use the computation rule for `Submodule.mapQ` and simplify the subtype map. | `:= sorry` computation proposition |
| `Submodule.Tower.quotientProjection_mkQ` | Use the computation rule for `Submodule.mapQ` and simplify the identity map. | `:= sorry` computation proposition |
| `Submodule.Tower.quotientInclusion_injective` | Use quotient induction and the quotient-kernel criterion to recover membership in `K.submoduleOf L`. | `:= sorry` proposition |
| `Submodule.Tower.quotientProjection_surjective` | Lift a quotient representative through `L.mkQ_surjective` and apply the projection computation rule. | `:= sorry` proposition |
| `Submodule.Tower.exact_quotientInclusion_quotientProjection` | Identify range and kernel by quotient induction and the two representative formulas. | `:= sorry` proposition |
| `Submodule.Tower.finiteMiddle` | Apply finite-module extension across the standard exact row `K → L → L / K`. | Prop-valued class evidence via `:= sorry` |
| `Submodule.Tower.projectiveMiddle` | Transfer projectivity to `K.submoduleOf L` and apply `Module.Projective.of_submodule_quotient`. | Prop-valued class evidence via `:= sorry` |
| `Submodule.Tower.finiteAmbient` | Combine `finiteMiddle` with finite-module extension across `L → M → M / L`. | Prop-valued class evidence via `:= sorry` |
| `Submodule.Tower.projectiveAmbient` | Combine `projectiveMiddle` with `Module.Projective.of_submodule_quotient` for `L ≤ M`. | Prop-valued class evidence via `:= sorry` |
| `Submodule.Tower.finiteTotalQuotient` | Apply finite-module extension to the canonical exact quotient row. | Prop-valued class evidence via `:= sorry` |
| `Submodule.Tower.projectiveTotalQuotient` | Realize the quotient-row image as a projective submodule with projective quotient and apply `Module.Projective.of_submodule_quotient`. | Prop-valued class evidence via `:= sorry` |
| `Module.Determinant.SubmoduleTower.commutes` | Check the two maps on pure tensors, expand all four determinant comparison specifications, and use exterior-product associativity plus quotient representative identities. | `:= sorry` coherence proposition |
| `Module.Determinant.SubmoduleTower.commutes_apply` | Evaluate the linear-map equality `commutes` on the displayed pure tensor. | `:= sorry` computation proposition |

## Data audit

`quotientInclusion` and `quotientProjection` are explicit `Submodule.mapQ` maps.  `leftIso`,
`rightIso`, `totalIso`, and `quotientIso` are explicit applications of the canonical exact-row
comparison; `viaMiddle` and `viaTotalQuotient` are explicit composites with tensor congruence and
associativity.  Their `#print axioms` output may inherit proposition-valued proof debt from the
comparison laws and class evidence, but no carrier, map, or coherence route is itself selected by a
whole-data `sorry`.
