# API Rationale: Lemma 15.84.7

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.exists_stage_of_isPerfectOver` | Object-descent theorem returning a stage and comparison without defining a noncanonical global stage selector. |
| `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.homDiagram_isColimit_exists` | Canonical filtered-colimit certificate for the stage Hom diagram. |
| `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.hom_factor` | Operational existence form for factoring one target morphism through a stage. |
| `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.hom_eventually_eq` | Operational eventual-equality form needed to compare two stage representatives. |
| `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.isRelativePerfectCategoryColimit` | Combines object descent and Hom colimits into the category-level criterion. |
| `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.IsRelativePerfectCategoryColimit` | Named proposition packaging the exact operational colimit obligations. |
| `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.IsRelativePerfectCategoryColimit.spec` | Projection back to the supplied category-colimit certificate for downstream reuse. |

The rooted relative diagram owns the actual transition maps.  Existential stage results remain
propositions, while the category-colimit predicate records only explicit certificates supplied by
the caller.
