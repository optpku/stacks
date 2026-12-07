# Proof Debt: Object Properties

The replacement conditions in this layer are `Prop`-valued.  Data-bearing owners, such as the
triangle lift, specify their objects and maps explicitly and defer only membership, naturality,
and coherence fields.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `ObjectProperty/Cover` | `top_objectProperty_has_self_epi_cover`, `instHasEpiCoverTop` | Use identity epimorphisms to cover every object by the top property. |
| `ObjectProperty/Cover` | `top_objectProperty_has_self_mono_embedding`, `instHasMonoEmbeddingTop` | Use identity monomorphisms to embed every object into the top property. |
| `ObjectProperty/Cover/Opposite` | `HasEpiCover.op`, `HasEpiCover.unop`, `HasMonoEmbedding.op`, `HasMonoEmbedding.unop` | Opposite epimorphisms are monomorphisms and conversely, with membership transported by Mathlib's `ObjectProperty.op` and `.unop`. |
| `ObjectProperty/Cover/Opposite` | `HasEpiCover.of_op`, `HasEpiCover.of_unop`, `HasMonoEmbedding.of_op`, `HasMonoEmbedding.of_unop` | Apply the preceding opposite transports and the definitional involutivity of `op` and `unop`. |
| `ObjectProperty/Cover/Opposite` | `HasEpiCover.of_le`, `HasMonoEmbedding.of_le` | Retain a chosen cover or embedding and use the supplied inclusion to enlarge its property witness. |
| `ObjectProperty/Triangle` | vertex membership, edge naturality, and lift computation | Lift a triangle whose vertices satisfy a shift-stable property to the full subcategory.  The projection, edge, and lift data are explicit. |
| `ObjectProperty/Triangle/Inclusion` | `triangle.lift.inclusionIso` component coherence and naturality | Compare a lifted triangle mapped along the full-subcategory inclusion with the original ambient triangle.  The componentwise isomorphism and natural isomorphism data are explicit. |
| `ObjectProperty/Zero` | `isZero_isClosedUnderIsomorphisms`, `isZero_isStableUnderRetracts`, `isZero_isTriangulated` | Transport zero-object witnesses across an isomorphism or retract, and use the standard zero and two-out-of-three properties of distinguished triangles. |
| `ObjectProperty/FactorThrough` | monotonicity, `RespectsLeft`, `RespectsRight`, and explicit composition lemmas | Retain the chosen midpoint under pre- and postcomposition and transport its object-property witness along an inclusion.  The midpoint and both maps are explicit data. |
| `ObjectProperty/FullSubcategory/Restriction/Additive` | `FullSubcategory.restrict.additive` | Unfold restriction to a full-subcategory lift and apply the additive inclusion, composition, and lift instances without searching back through the restricted functor. |
