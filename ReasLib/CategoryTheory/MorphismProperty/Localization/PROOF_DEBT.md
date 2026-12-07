# Proof Debt: Pretriangulated Localizations

`Triangulated.lean` owns the reusable zero-object criteria for the canonical localization of a
triangulation-compatible morphism property.  Every deferred item below is proposition-valued;
the localization functor, its target category, and all triangle/retract data remain canonical
Mathlib data.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `MorphismProperty/Localization/Denominator/{Comma,Final}` | localization-inverse naturality, refinement/equalization lemmas, final/initial instances, colimit/limit existence bridges | Represent localized maps by left or right fractions.  The explicit denominator functors contain all object and map data; only commutativity, refinement, and universal-property propositions are deferred. |
| `MorphismProperty/Localization/Kernel` | `Localization.kernel_eq_model`, `Localization.objectIsZero_iff_model` | The equivalence from the canonical localization model to any chosen localization preserves and reflects zero objects; use its comparison isomorphism with the localization functor. |
| `MorphismProperty/Localization/Triangulated/Kernel` | `Localization.kernel_trW_eq_saturation`, `Localization.kernel_trW_eq_self` | Rewrite the cone-defined system of the localization kernel as the inverse image of isomorphisms, identify it with the canonical saturation closure, and specialize to a fixed point. |
| `MorphismProperty/Localization/Triangulated/DenominatorTriangle/Basic` | `TriangleDenominator.objectProperty_iff`, constructor/projection computation lemmas, `TriangleDenominator.identity_mem` | Unfold the full-subcategory predicate and the two canonical comma lifts; the data owners themselves are explicit and only their naturality/property fields are deferred. |
| `MorphismProperty/Localization/Triangulated/DenominatorTriangle/Rotation` | `TriangleDenominator.inverseImage_rotate`, rotation computation and projection-comparison lemmas | Use rotation invariance of distinguished triangles and `W.IsCompatibleWithShift`; transport closure through under-category isomorphisms using `W.RespectsIso`. |
| `MorphismProperty/Localization/Triangulated/DenominatorTriangle/Filtered` | `TriangleDenominator.isFiltered`, `TriangleDenominator.projection₁_final`, `TriangleDenominator.projection₂_final`, `TriangleDenominator.projection₃_final` | Complete denominators by compatible distinguished triangles, equalize their three components using the fraction calculi, and transfer finality of the first projection through rotation. |
| `MorphismProperty/Localization/Triangulated` | `objectIsZero_iff_exists_distinguished_retract` | Combine the additive zero-object criterion with a shifted split biproduct triangle, and map a distinguished retract triangle to the pretriangulated localization. |
| `MorphismProperty/Localization/Triangulated` | `objectIsZero_iff_zero_from_zero_mem` | In a saturated system, identify the canonical zero morphism `0 ⟶ X` with a morphism inverted exactly when `W.Q.obj X` is zero. |
| `MorphismProperty/Localization/Triangulated` | `objectIsZero_iff_zero_to_zero_mem` | Dualize the canonical zero-denominator criterion for `X ⟶ 0`. |
| `MorphismProperty/Localization/Triangulated` | `objectIsZero_iff_exists_distinguished_obj3_eq` | Use the contractible distinguished triangle and the distinguished-retract criterion to replace a retract witness by an exact third vertex. |
| `MorphismProperty/Localization/Triangulated` | `objectIsZero_tfae_of_compatibleWithTriangulation` | Assemble the additive three-condition TFAE with the distinguished-retract equivalence. |
| `MorphismProperty/Localization/Triangulated` | `objectIsZero_tfae_of_saturated_compatibleWithTriangulation` | Assemble the unsaturated criterion with both canonical zero denominators and the exact-third-vertex criterion. |
