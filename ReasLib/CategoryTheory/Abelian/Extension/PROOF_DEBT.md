# Proof Debt: Fixed-Endpoint Extensions

The `Extension` API keeps middle objects, endpoint maps, pullback/pushout objects, and Baer-sum
objects as explicit data.  Deferred declarations are limited to proposition-valued exactness,
isomorphism, functor-law, and comparison obligations.  In particular, the library deliberately
does not select an inverse to `ExtensionClass.toExt` from the deferred theorem
`toExt_bijective`; consumers use the forward additive map and the bijectivity statement instead.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Extension/Basic` | `Extension.Hom.{comp_comm_f, comp_comm_g, assoc, id_comp, comp_id}` | Verify the endpoint equations and category laws for fixed-endpoint extension morphisms. |
| `Extension/Basic` | `Extension.Hom.{toShortComplex_comm₁₂, toShortComplex_comm₂₃, toShortComplex_id, toShortComplex_comp}`, `Extension.toShortComplexFunctor_faithful` | Compare fixed-endpoint maps with short-complex maps and prove the canonical forgetful functor is faithful. |
| `Extension/Isomorphism` | `Extension.isomorphic_iff_isIsomorphic`, `ExtensionClass.mk_eq_mk_of_{isIsomorphic,isomorphic,hom}` | Relate the componentwise endpoint presentation, the categorical isomorphism setoid, and its quotient. |
| `Extension/Isomorphism` | `Extension.Hom.isIso`, `Extension.isIsomorphic_iff_nonempty_hom` | Apply the short five lemma: every morphism between fixed-endpoint short exact sequences is invertible on its middle object. |
| `Extension/PullPush` | `Extension.{pullbackInclusion_condition,pullbackInclusion_comp_fst,pullbackInclusion_comp_snd,pullbackShortExact}` | Establish the pullback square equations and short exactness of the explicitly chosen pullback extension. |
| `Extension/PullPush` | `Extension.{pushoutProjection_condition,pushoutInl_comp_projection,pushoutInr_comp_projection,pushoutShortExact}` | Establish the pushout square equations and short exactness of the explicitly chosen pushout extension. |
| `Extension/PullPush` | `Extension.{isIsomorphic_pullback,isIsomorphic_pushout}`, `ExtensionClass.{pullback_mk,pushout_mk,pullback_id,pushout_id,pullback_comp,pushout_comp,pullback_pushout}` | Prove quotient descent and the identity, composition, and exchange laws for endpoint base change. |
| `Extension/BaerSum` | `Extension.{split_zero,splitShortExact,biprodExtension_zero,biprodExtensionShortExact}` | Verify exactness of the explicit split and coordinatewise biproduct extensions. |
| `Extension/BaerSum` | `Extension.{isIsomorphic_biprodExtension,isIsomorphic_neg,isIsomorphic_baerSum}`, `ExtensionClass.{neg_mk,baerSum_mk,pullback_baerSum,pushout_baerSum,pullback_neg,pushout_neg}` | Descend the Baer operations through the isomorphism quotient and prove their base-change compatibility. |
| `Extension/Ext` | `Extension.{extClass_eq_of_isIsomorphic,extClass_eq_zero_of_section,pullback_extClass,pushout_extClass,baerSum_extClass}` | Identify fixed-endpoint extensions with Mathlib degree-one `Ext` classes and their canonical operations. |
| `Extension/Ext` | `ExtensionClass.{toExt_mk,toExt_pullback,toExt_pushout,toExt_zero,toExt_neg,toExt_baerSum,toExt_add}` | Show that the quotient-level bridge computes on representatives and respects base change and the chosen Baer operations. |
| `Extension/Classification` | `ExtensionClass.{toExt_sub,toExt_nsmul,toExt_zsmul,toExt_bijective}` | Transfer the additive group laws from Mathlib `Ext B A 1` to extension classes without constructing an unproved inverse. |
| `Extension/Classification` | `ExtensionClass.{pullback_zero,pullback_add,pullback_sub,pushout_zero,pushout_add,pushout_sub}` | Prove that quotient base changes preserve the Baer additive structure. |
| `Extension/Classification` | `ExtensionClass.{pullbackAddHom_apply,pushoutAddHom_apply,pullbackAddHom_id,pushoutAddHom_id,pushoutAddHom_map_id,pullbackAddHom_map_id,pullbackAddHom_comp,pushoutAddHom_comp,pullback_pushout_addHom,pushoutAddHom_map_comp,pullbackAddHom_map_comp,baseChange_naturality,pullbackNatTrans_naturality,pullbackNatTrans_id,pullbackNatTrans_comp}` | Supply the additive and categorical identity, composition, and exchange laws needed by the extension-class bifunctor. |
| `Extension/Classification` | `ExtensionClass.toExt.{addHom_pushout,natTransObj_naturality}` | Show that the forward degree-one bridge is a natural transformation to Mathlib's `Abelian.extFunctor 1`. |
| `Extension/ThreeByThree` | `Extension.ThreeByThree.{right_comm,pullback_isIsomorphic,nonempty_of_isIsomorphic,nonempty_iff_exists_isIsomorphic,nonempty_iff_exists_pullback,comp_eq_zero_iff_nonempty}` | Relate explicit three-by-three data, pullback presentations, extension classes, and the vanishing Yoneda product. |
| `Extension/Yoneda` | `YonedaExtension.{firstMap_comp_lastMap,shortExact,equivalent_of_toExtension_isIsomorphic}` | Extract the degree-one fixed-endpoint extension and compare its categorical isomorphisms with endpoint-fixed ladders. |
| `Extension/Yoneda/Quotient` | `YonedaExtension.Quotient.{Index.one_two,Index.two_length,firstMap_comp_next,π_comp_map,mapMono,row_exact,property,obj_row,obj_firstMap,head}` | Construct and verify the explicit degree-lowering cokernel row. |
| `Extension/Yoneda/Ext` | `YonedaExtension.{Degree.succ,toExt_one,toExt_succ,toExt_surjective,toExt_eq_of_equivalent,equivalent_of_toExt_eq,equivalent_iff_toExt_eq}` | Compare recursive positive-degree Yoneda extensions with Mathlib `Ext` and prove classification by endpoint-fixed ladders. |

No public non-Prop field is a `sorry` placeholder.  The `sorryAx` reported by the local axiom
audits enters concrete constructors only through proof-irrelevant proposition-valued arguments or
law fields listed above; it never selects an unproved object, map, inverse, or representative.
