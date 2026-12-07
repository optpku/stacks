# API Rationale: Lemma 15.92.1

| Recalled API | Design reason |
|---|---|
| `RingHom.localizationAway_epi` | Localization away from one element is a categorical ring epimorphism; exposing this at the ring-hom level supplies the tensor-square and restriction consequences without chapter wrappers. |
| `CategoryTheory.DerivedCategory.localizationAwayTower` | The powered localization tower is canonical diagram data shared by every vanishing criterion. |
| `CategoryTheory.DerivedCategory.localizationAwayT` | The selected derived internal-Hom object names the obstruction once so all equivalent criteria compare to the same data. |
| `CategoryTheory.DerivedCategory.localizationAwayT_isHomotopyLimit` | This theorem connects the selected obstruction object with the tower's homotopy limit without making the limit proof part of the data definition. |
| `CategoryTheory.DerivedCategory.localizationAwayT_isZero_iff` | Vanishing of the selected object is the compact derived-categorical criterion and is exposed as an iff. |
| `CategoryTheory.DerivedCategory.localizationAwayDerivedHomVanishingCondition_iff` | This bridges the object-level zero condition to the source-facing quantified predicate. |
| `ModuleCat.moduleLocalizationAwayTVanishing` | The module specialization packages the same obstruction for degree-zero objects without forcing users through derived-category coercions. |
| `ModuleCat.moduleLocalizationAwayTVanishing_iff` | The iff proves that the module predicate is exactly the generic derived condition, preventing two competing notions. |
| `CategoryTheory.DerivedCategory.LocalizationAway.extVanishing` | All-degree Ext vanishing is the classical computational formulation and remains a named predicate. |
| `DerivedCategory.localizationAwayDerivedHomVanishingCondition` | All-source derived-Hom vanishing is the invariant owner predicate used to define derived completeness. |
| `CategoryTheory.DerivedCategory.LocalizationAway.cohomologyTVanishing` | Cohomologywise vanishing of the obstruction separates the criterion degree by degree. |
| `CategoryTheory.DerivedCategory.LocalizationAway.cohomologyLowExtVanishing` | Low-Ext vanishing is the smallest cohomological test needed by the source statement. |
| `CategoryTheory.DerivedCategory.LocalizationAway.ProductCone` | A chosen product cone is concrete categorical data required to write the explicit Milnor difference map. |
| `CategoryTheory.DerivedCategory.LocalizationAway.productDifference` | The explicit shift-difference endomorphism is reusable data rather than an equation hidden inside a proof. |
| `CategoryTheory.DerivedCategory.LocalizationAway.productDifferenceIsIsoAt` | This predicate records invertibility for a particular product cone, keeping the choice visible. |
| `CategoryTheory.DerivedCategory.LocalizationAway.productDifferenceIsIso` | The product-independent predicate hides only provably irrelevant cone choices and is the stable public criterion. |
| `CategoryTheory.DerivedCategory.LocalizationAway.productDifference_comp_projection` | The component formula is exposed as the defining equation needed for calculations and uniqueness. |
| `CategoryTheory.DerivedCategory.LocalizationAway.extVanishing_iff_derivedHomVanishing` | This equates the classical all-degree and invariant all-source formulations. |
| `CategoryTheory.DerivedCategory.LocalizationAway.t_isZero_iff_cohomologyTVanishing` | It reduces zero-object detection to cohomology without changing the selected obstruction. |
| `CategoryTheory.DerivedCategory.LocalizationAway.cohomologyTVanishing_iff_lowExtVanishing` | It identifies the cohomological and low-Ext tests at their weakest shared assumptions. |
| `CategoryTheory.DerivedCategory.LocalizationAway.t_isZero_iff_rhom_isZero` | It ties the selected obstruction directly to the derived internal-Hom formulation. |
| `CategoryTheory.DerivedCategory.LocalizationAway.t_isZero_iff_productDifference_isIso` | It connects vanishing to an explicit map for callers already carrying a product cone. |
| `CategoryTheory.DerivedCategory.LocalizationAway.t_isZero_iff_productDifferenceIsIso` | The cone-independent endpoint gives the source's clean criterion without exposing arbitrary choices. |

The API deliberately separates canonical tower/internal-Hom data, predicates, and equivalence
theorems. Product cones remain explicit where maps depend on them; only the final invariant
criterion quantifies away that choice. The chapter file adds no alternate construction.
