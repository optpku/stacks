# Bounded Derived-Category Proof Debt

`DerivedCategory/BoundedLocalization.lean` owns the canonical bounded-above and bounded `Qh`
functors. Their object and morphism maps are the deterministic full-subcategory lifts of the
ambient `DerivedCategory.Qh`; the only deferred fields used by these non-Prop definitions are the
proposition-valued membership certificates `DerivedCategory.Minus.Qh.object_mem` and
`DerivedCategory.Bounded.Qh.object_mem`. The file-level `#print axioms` commands audit this boundary.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/BoundedLocalization` | `DerivedCategory.Plus.Q.additive` | Combine additivity of the bounded-below homotopy quotient and the bounded-below homotopy-to-derived localization. |
| `DerivedCategory/BoundedLocalization` | the three `Qh.object_mem` lemmas | Convert boundedness of a homotopy representative into the corresponding cohomological bound after ambient localization. |
| `DerivedCategory/BoundedLocalization` | the three `Representative.homology_eventually_zero` lemmas | Transfer the cohomological bound across the canonical `Q.objObjPreimageIso`. |
| `DerivedCategory/BoundedLocalization` | three `Qh.kernel_eq_acyclic` lemmas | Restrict `DerivedCategory.Qh_kernel_eq_subcategoryAcyclic` to each canonical bounded full subcategory. |
| `DerivedCategory/BoundedLocalization` | three `Qh.essSurj` lemmas | Produce bounded representatives, or obtain essential surjectivity from the canonical localization structures. |
| `DerivedCategory/BoundedLocalization` | `Minus.Qh.commShift`, `Bounded.Qh.commShift` and the two `Qh.isTriangulated` instances | Lift the ambient shift comparison and exactness through the bounded full-subcategory inclusions. |
| `DerivedCategory/BoundedLocalization` | `Minus.Qh.isLocalization`, `Bounded.Qh.isLocalization` | Establish the universal localization property at the namespaced bounded quasi-isomorphism owners; Mathlib supplies the `Plus` case. |

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/Bounded/Diagram` | `IsUniformlyBounded.isGE`, `isLE`, `whisker`, `of_iso`, `mono` | Specialize the generic t-structure diagram API to the canonical derived t-structure. |
| `DerivedCategory/Bounded/Homology` | `Minus.homologyFunctor.isHomological`, `Bounded.homologyFunctor.isHomological` | Restrict ambient derived cohomology and its homological structure to the canonical bounded full subcategories. |
| `DerivedCategory/Bounded/TStructure` | the `Minus` and `Bounded` t-structure bound, vanishing, and conservativity declarations | Reflect the ambient canonical t-structure through the fully faithful inclusions and expose homology detection without forcing downstream users through `ι`. The t-structure data owners are explicit abbreviations. |
| `DerivedCategory/Bounded/SingleFunctor` | the `Minus` and `Bounded` `single_obj_mem` and `singleFunctor.additive` declarations | Lift the ambient single-object family to the bounded full subcategories and discharge membership and additivity laws. |
| `DerivedCategory/Bounded/SingleFunctor/Localization` | the three `singleFunctor.fromHomotopy.additive` instances | Assemble additivity of the homotopy single-object functor followed by the canonical localization. The model functors and comparison isomorphisms themselves are explicit. |
| `DerivedCategory/Bounded/SingleFunctor/Computation` | component and naturality lemmas for `compQhIso`, `compInclusionIso`, and `fromHomotopy.iso` | Expose the explicit localization comparisons after the fully faithful bounded inclusions, hiding the internal `preimageIso` construction from downstream proofs. |
| `DerivedCategory/Bounded/SingleFunctor/Homology` | the `Minus` and `Bounded` `isZero_homology_of_ne` lemmas | Transfer the standard off-diagonal homology computation for single complexes to the bounded derived single-object functors. |
| `Algebra/Homology/CochainComplex/Bounded/Exact` | `CochainComplex.Plus`, `CochainComplex.Minus`, and `CochainComplex.Bounded` `inclusion_preservesFiniteLimits` / `inclusion_preservesFiniteColimits` | Show that finite diagrams in each bounded complex category have the same chosen limits and colimits after inclusion into all cochain complexes. |
| `DerivedCategory/Bounded/DeltaFunctor` | `DerivedCategory.Plus.Delta.triangle_distinguished`, `DerivedCategory.Plus.Delta.naturality`, `DerivedCategory.Plus.Delta.functor_toFunctor`, `DerivedCategory.Plus.Delta.functor_δ` | Transport the ambient short-exact-sequence triangle across `DerivedCategory.Plus.Qh.compInclusionIso`, then reflect distinguishedness and naturality through the fully faithful inclusion `D⁺(C) ⥤ D(C)` and unfold the delta-functor packaging. |
