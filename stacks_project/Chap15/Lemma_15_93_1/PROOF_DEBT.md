# API Rationale: Lemma 15.93.1

| Recalled API | Design reason |
|---|---|
| `ModuleCat.DerivedComplete.property` | The full subcategory is selected by one object property, keeping membership definitionally tied to derived completeness. |
| `ModuleCat.DerivedComplete.category` | The bundled category is concrete data derived from the property and gives downstream code a stable type. |
| `ModuleCat.DerivedComplete.inclusion` | The canonical full-subcategory inclusion is exposed as functor data for exactness, limits, and adjunction statements. |
| `ModuleCat.DerivedComplete.Reflector` | A reflector structure packages objectwise completions, units, and universal laws coherently. |
| `ModuleCat.DerivedComplete.isWeakSerreClass` | Weak-Serre closure is canonical structure on this subcategory and supplies the abelian result. |
| `ModuleCat.DerivedComplete.abelian` | The abelian instance lets kernels, cokernels, and exactness use standard category APIs. |
| `ModuleCat.DerivedComplete.hasLimits` | Arbitrary limits exist without finite-generation assumptions and are exposed as canonical category structure. |
| `ModuleCat.DerivedComplete.inclusion_exact` | Exactness is a property of the canonical inclusion, not a second functor. |
| `ModuleCat.DerivedComplete.inclusion_preservesLimits` | Limit preservation records that limits are computed in the ambient module category. |
| `ModuleCat.DerivedComplete.hasColimits` | Under finite generation, arbitrary colimits are canonical structural data on the reflective subcategory. |
| `ModuleCat.DerivedComplete.inclusion_isRightAdjoint` | Right-adjoint status captures the reflector universal property at the inclusion-functor level. |
| `ModuleCat.DerivedComplete.existsReflector` | Existence is established propositionally before any reflector data is globally selected. |
| `ModuleCat.DerivedComplete.chosenReflector` | One noncomputable selection gives downstream APIs stable completion objects and maps. |
| `ModuleCat.DerivedComplete.chosenReflector_spec` | The specification audits that the selected data satisfies the existential universal property. |
| `ModuleCat.DerivedComplete.chosenReflectionIso` | Every supplied reflection is canonically isomorphic to the chosen one, proving choice independence. |
| `DerivedCategory.localizationAwayDerivedHomVanishingCondition` | This is the semantic vanishing predicate from which derived completeness is defined. |
| `DerivedCategory.IsDerivedCompleteWithRespectTo` | The derived-category predicate is the invariant owner notion for complexes. |
| `DerivedCategory.isDerivedCompleteWithRespectTo_iff` | The iff exposes the predicate's localization-away criterion without unfolding its definition. |
| `DerivedCategory.derivedCompleteObjectProperty` | Packaging as an object property supports full-subcategory and cohomology-in constructions. |
| `ModuleCat.IsDerivedCompleteWithRespectTo` | The module specialization avoids repeated embedding into the derived category. |
| `ModuleCat.derivedCompleteObjectProperty` | The module object-property view is the input used by the full subcategory in this lemma. |
| `CategoryTheory.DerivedCategory.localizationAwayDerivedHomVanishingCondition` | This exported path preserves historical chapter lookup while sharing the root declaration. |
| `CategoryTheory.DerivedCategory.IsDerivedCompleteWithRespectTo` | The namespaced export is compatibility only and does not create a competing predicate. |
| `CategoryTheory.ModuleCat.IsDerivedCompleteWithRespectTo` | The older parent-namespace path remains available as an export of the canonical module predicate. |

The interface separates category/functor data, structural instances, and universal-property proofs.
Noncomputable choice occurs only in `chosenReflector`, after Prop-valued existence; its spec and
comparison isomorphism make the choice auditable. Historical paths are exports, not duplicate APIs.
