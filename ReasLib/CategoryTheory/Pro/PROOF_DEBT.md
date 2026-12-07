# Pro-Object Proof Debt

All deferred terms in these leaves are proposition-valued. The concrete
representative, reindexing, and comparison-map definitions are explicit; proof
work should target the named units below rather than chapter-facing shims.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Pro/Basic` | `IsCofiltered.isEssentiallyConstant_iff_exists_limIsoYoneda` | Identify an essentially constant cofiltered presentation with a pro-object isomorphic to a constant one. |
| `Pro/Constant` | `Pro.IsConstant.of_iso`, `Pro.IsConstant.of_value_iso` | Transport the canonical constant-pro-object condition across pro-object and value-object isomorphisms; comparison of two values is the explicit `Pro.constantValueIso`. |
| `Pro/HomColimit` | `Pro.homColimit.map_id`, `map_comp`, `natTransEquivLimit_π_apply` | Compute the contravariant Hom-colimit action of presented pro-morphisms and its compatible-family formula. |
| `Pro/Sequential/Basic` | `SequentialHom.refineNaturality`, the naturality fields of `SequentialHom.id` and `SequentialHom.comp` | Establish the concrete natural transformations stored by sequential refinement, identity, and composition. |
| `Pro/Sequential/Basic` | `refine_reindex`, `refine_hom_app`, `id_reindex`, `id_hom_app`, `comp_reindex`, `comp_hom_app` | Compute the explicit representative operations. |
| `Pro/Sequential/Realization` | `toHom_id`, `toHom_comp` | Compute identity and composition after realization in the canonical pro-Hom. |
| `Pro/Sequential/CommonRefinement` | `comp_id_equivalent`, `id_comp_equivalent`, `comp_assoc_equivalent`, `equivalentEquivalence`, `toHom_surjective`, `toHom_refine`, `toHom_eq_iff` | Prove the common-refinement quotient and its comparison with pro-object morphisms. |
| `Pro/Sequential/CommonRefinement` | `quotientToHom_mk`, `quotientToHom_bijective` | Establish the canonical comparison from common-refinement classes to pro-morphisms. No inverse or chosen representative is constructed before bijectivity is proved. |
| `Pro/Sequential/Quotient` | `Equivalent.comp`, `Quotient.comp_mk`, `quotientToHom_id`, `quotientToHom_comp` | Descend identity and composition to common-refinement classes and compute their canonical pro-morphisms. |
| `Pro/Sequential/Quotient/Functoriality` | `Quotient.map_mk`, `map_id`, `map_comp`, `toHom_map_isIso` | Descend stagewise postcomposition and preserve invertibility of the associated pro-morphism. |
| `Pro/Sequential/Quotient/NatTrans` | `Quotient.quotientToHom_ofNatTrans`, `ofNatTrans_id`, `ofNatTrans_comp`, `map_ofNatTrans` | Compute the canonical class of a natural transformation and identify its pro-morphism with `Pro.lim.map`. |
| `Pro/Sequential/Functoriality` | the naturality field of `SequentialHom.map`, `map_reindex`, `map_hom_app`, `map_id`, `map_comp` | Construct and compute postcomposition of concrete sequential representatives. |
| `Pro/Sequential/CommonRefinement/Functoriality` | `Equivalent.map` | Show that representative postcomposition descends through common refinement. |
| `Pro/Representative` | `CostructuredArrow.homColimitComparison_app` | Compute the comparison induced by a map from one stage. |
| `Pro/Representative` | `CostructuredArrow.isHomColimitRepresentative_iff` | Characterize an invertible comparison by objectwise bijectivity. |
| `Pro/Representative` | `Pro.hasValue_iff_isConstant_lim`, `CostructuredArrow.hasValue`, `Pro.hasValue_iff_exists_homColimitRepresentative`, `Pro.HasValue.exists_homColimitRepresentative` | Relate a Hom-colimit value to the canonical pro-object and to a stage-level representing map. |
| `Pro/Value` | `Pro.exists_hasValue_iff_essentiallyConstant`, `Pro.HasValue.of_iso`, `Pro.HasValue.essentiallyConstant`, `IsCofiltered.IsEssentiallyConstant.exists_hasValue` | Transport and compare values across isomorphisms, and relate an essentially constant cofiltered presentation to a constant pro-object. |
| `Pro/Value` | `Pro.HasValue.map` | Preserve a specified value under postcomposition, without selecting a new representative. |
| `Pro/Sequential/Diagonal` | `diagonalChain_reindex_le` | Bound the composed row reindex by the selected diagonal stage under `h_ge`, `k ≤ j`, and `n ≤ j`. |
| `Pro/Sequential/Diagonal` | `diagonalRowToHom.app_naturality` | Prove naturality in the target object of each stagewise row-to-diagonal Hom map. |
| `Pro/Sequential/Diagonal` | `diagonalRowToHom.cocone_naturality` | Prove cocone naturality for the row-to-diagonal Hom maps along transitions of the row index. |
| `Pro/Sequential/Diagonal` | `iteratedHomToDiagonal.compatibility` | Show compatibility of the row maps with `Pro.homColimit.map (r k).toHom` in the outer colimit. |
| `Pro/Sequential/Diagonal` | `diagonalHomComparisonIso.hom_inv_id` | Prove that the explicit diagonal Hom comparison followed by its explicit inverse is the identity. |
| `Pro/Sequential/Diagonal` | `diagonalHomComparisonIso.inv_hom_id` | Prove that the explicit inverse followed by the diagonal Hom comparison is the identity. |
| `Pro/Sequential/Diagonal` | `comparisonIso.naturality` | Prove naturality of the componentwise equivalence built from the caller-supplied comparison bijections. |
| `Pro/Sequential/Diagonal` | `isoDiagonalPro_hom_comparison` | The canonical isomorphism `isoDiagonalPro` (preimage of the composite comparison iso) intertwines the given comparison with `diagonalProHomComparison`. |
| `Pro/Sequential/Shift` | `Pro.SequentialHom.ofShiftNatTrans_reindex_apply`, `ofShiftNatTrans_hom_app`, `ofShiftNatTrans_naturality`, `ofNatTrans_reindex`, `ofNatTrans_hom_app`, `ofNatTrans_id`, `comp_ofNatTrans`, `toHom_ofNatTrans`, `map_ofNatTrans`, `toHom_map_ofNatTrans`, `ofOrderDualNatTrans_hom_app` | Compute canonical shifted and unshifted sequential representatives and their realized pro-morphisms. |
| `Pro/Sequential/Isomorphism` | `isIso_toHom_of_hasRepresentativeInverse`, `hasRepresentativeInverse_of_isIso_toHom`, `isIso_toHom_iff_hasRepresentativeInverse`, `isIso_toHom_map`, `isIso_toHom_whiskerRight` | Translate inverse representatives modulo common refinement into categorical invertibility in `Pro C` and transport it along stagewise functors. |
| `Pro/Sequential/Isomorphism` | `HasRepresentativeInverse.map`, `HasRepresentativeInverse.targetTransition_factors`, `HasRepresentativeInverse.sourceTransition_factors` | Preserve representative inverses under functors and extract their eventual stage factorizations. |
| `Pro/Sequential/Distinguished/EssentiallyConstant` | `EssentiallyConstant.existsStageRepresentative`, `existsValueTriangle`, `middle` | Glue outer essentially constant sequential triangle systems through pretriangulated exactness. |
| `Pro/Sequential/Distinguished/ProZero` | `ProZero.toHom_isIso`, `quotientToHom_isIso`, `hasRepresentativeInverse` | Use a pro-zero third system and sequential triangle exactness to obtain the canonical realized pro-isomorphism, its quotient formulation, and its representative inverse. |
