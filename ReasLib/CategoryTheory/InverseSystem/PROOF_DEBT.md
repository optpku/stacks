# Proof Debt: Inverse-System API

The inverse-system leaves own reusable statement-level interfaces. Concrete
objects, transition maps, tails, and decomposition data are explicit; the
listed deferred terms are proposition-valued composition, naturality, or
existence-equivalence obligations.

| Area | Owner leaf | Deferred proposition-level API |
|---|---|---|
| Milnor product maps | `InverseSystem/Milnor` | `SequentialInverseSystem.milnorDifferenceMap_comp_π`, `productMap_comp_π`, and `milnorDifferenceMap_naturality` |
| Milnor transport | `InverseSystem/Milnor/Transport` | `familyIso_hom_app`, `familyIso_inv_app`, the `productIso` hom/inv and projection formulas, and the hom/inv Milnor-difference commutation formulas. The data definitions `familyIso`, `hasProductOfIso`, and `productIso` have no `sorryAx`. |
| Additive Mittag-Leffler bridge | `InverseSystem/MittagLeffler/AddCommGrp` | `SequentialInverseSystem.isMittagLeffler_iff_forget` |
| Finite-product Mittag-Leffler envelopes | `InverseSystem/MittagLeffler/Envelope` | `FiniteProductEnvelope.tower_step`, `ιApp_naturality`, `ι_app`, `ιApp_comp_retraction`, the split-mono/mono and split-epi instances, `isMittagLeffler`, and `isMittagLeffler_hasMonoEmbedding`. The product objects, coordinate maps, tower, comparison, retraction, and zero extension are explicit data with no `sorryAx`. |
| Sequential Mittag-Leffler tails | `InverseSystem/MittagLeffler/Shift` | `SequentialInverseSystem.isMittagLeffler_shift` and `isMittagLeffler_shift_iff` |
| Mittag-Leffler short exact rows | `InverseSystem/MittagLeffler/ShortExact` | `ShortComplex.ShortExact.MittagLeffler.right_of_middle`, `Right.left_iff_middle_of_eventuallyZero`, `Right.left_iff_middle_of_constant`, and `Right.left_iff_middle_of_essentiallyConstant` |
| Countable Mittag-Leffler limits | `InverseSystem/MittagLeffler/CountableLimit` | `ShortComplex.ShortExact.limit_of_countable_isMittagLeffler` |
| Sequential Mittag-Leffler limits | `InverseSystem/MittagLeffler/Limits` | `ShortComplex.ShortExact.limit_exact`, `limit_mono_f`, `limit_of_isMittagLeffler`, and `ComposableArrows.Exact.limit_tail_of_isMittagLeffler` |
| Homology of Mittag-Leffler limits | `InverseSystem/MittagLeffler/Homology` | `SequentialInverseSystem.limitPostHomology_isIso` |
| Preorder-indexed inverse systems | `InverseSystem/{Preorder,EventualZero}` | `PreorderInverseSystem.transitionMap_comp` and `PreorderInverseSystem.Transition.EventuallyZero` |
| Sequential tail decompositions | `InverseSystem/TailDecomposition` | `SequentialInverseSystem.TailDecomposition.HasLimit.iff_split` and `.iff_essentiallyConstant` |
| Tail biproduct decompositions | `InverseSystem/TailBiproduct` | `PreorderInverseSystem.tailBiproductIso_hom_naturality` and `IsCofiltered.IsEssentiallyConstant.iff_hasTailBiproductDecomposition` |
