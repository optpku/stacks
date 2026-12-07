# Limits Proof Debt

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Limits/Countable` | `hasCountableCoproducts_of_sequentialColimits` | Construct countable coproducts as filtered colimits of finite subcoproducts, using the final sequential functor on finite subsets. |
| `Limits/Retract` | `hasColimit_isStableUnderRetracts`, `hasLimit_isStableUnderRetracts` | Split the endomorphism induced on the ambient (co)limit by a diagram retract and verify the universal property of the selected summand; obtain the limit statement dually. |
| `Limits/BinaryBiproduct/Colimit` | `PointwiseBiprodColimit.ι_naturality`, `PointwiseBiprodColimit.desc_fac`, `PointwiseBiprodColimit.desc_uniq` | Verify that the explicit pointwise legs form a cocone and that the explicit biproduct descent map has the colimit universal property. |
| `Limits/BinaryBiproduct/Colimit` | `colimitBiprodIso_ι_hom`, `colimitBiprodIso_hom_fst`, `colimitBiprodIso_hom_snd` | Identify the canonical colimit comparison on each diagram stage and on its two biproduct projections. |
| `Limits/BinaryBiproduct/Colimit` | `hasColimit_biprod_iff` | Use the explicit biproduct colimit in one direction and retract stability of `HasColimit` for the two summands in the other. |
| `Limits/FormalCoproduct/Singleton` | `toCoproductSingleton_naturality`, `coproductSingletonMap_id`, `coproductSingletonMap_comp` | Use `Sigma.ι_comp_map'`, `Sigma.map'_id_id`, and `Sigma.map'_comp_map'` to verify the singleton-replacement square and functoriality. |
| `Limits/FormalCoproduct/Singleton/Over` | `coproductSingletonMap_comm`, `toCoproductSingleton_naturality`, `coproductSingletonMap_id`, `coproductSingletonMap_comp` | Verify the slice triangles by coproduct extensionality and `Over.w`; the map's only deferred datum is this Prop-valued commutativity proof field. |
