# Proof Debt: Filtered Scalar-Extension Descent

`FilteredColimit.lean` keeps the two ring cocones, relative algebra maps, rooted pushout data,
derived-extension comparison isomorphisms, Hom transition functions, and target maps as explicit
data. The deferred units below are proposition-valued object descent, coherence, functor-law,
naturality, or colimit assertions. No stage complex, comparison morphism, or chosen representative
is hidden by `sorry`.

| File | Declaration | Proof body | Status |
| --- | --- | --- | --- |
| `ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/FilteredColimit.lean` | `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.exists_stage_of_isPerfectOver` | `:= sorry` | pending |
| `ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/FilteredColimit.lean` | `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.toStage_hom_comp` | `:= sorry` | pending; underlying ring-map form of functoriality and `toStage_natural` |
| `ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/FilteredColimit.lean` | `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.stageHomMap_id` | `:= sorry` | pending; identity coherence for explicit stage Hom maps |
| `ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/FilteredColimit.lean` | `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.stageHomMap_comp` | `:= sorry` | pending; composition coherence for explicit stage Hom maps |
| `ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/FilteredColimit.lean` | `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.stageHomMap_id_cat` | `:= sorry` | pending; `TypeCat.ofHom` identity law used by `stageHomFunctor` |
| `ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/FilteredColimit.lean` | `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.stageHomMap_comp_cat` | `:= sorry` | pending; `TypeCat.ofHom` composition law used by `stageHomFunctor` |
| `ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/FilteredColimit.lean` | `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.exists_stage_of_isPerfectOver` | `:= sorry` | pending; source-faithful root flat/finitely-presented hypotheses, with stage transport through explicit pushout data |
| `ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/FilteredColimit.lean` | `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.toTarget_hom_comp` | `:= sorry` | pending; source-to-target ring-map factorization through every stage |
| `ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/FilteredColimit.lean` | `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.stageToTargetHom_natural` | `:= sorry` | pending; compatibility of the concrete stage and target comparison isomorphisms |
| `ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/FilteredColimit.lean` | `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.homDiagram_natural` | `:= sorry` | pending; exact binder specialization of `stageToTargetHom_natural` |
| `ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/FilteredColimit.lean` | `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.homDiagram_natural_cat` | `:= sorry` | pending; bundled naturality law stored in `homDiagram` |
| `ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/FilteredColimit.lean` | `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.homDiagram_isColimit_exists` | `:= sorry` | pending; proposition-valued universal-property gate with explicit rooted stage/target maps |
| `ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/FilteredColimit.lean` | `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.hom_factor` | `:= sorry` | pending; source-facing factorization consequence of the Hom colimit |
| `ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/FilteredColimit.lean` | `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.hom_eventually_eq` | `:= sorry` | pending; source-facing eventual-equality consequence of the Hom colimit |
| `ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/FilteredColimit.lean` | `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.IsRelativePerfectCategoryColimit.spec` | `:= sorry` | pending; projection of the defining object/Hom conjunction |
| `ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/FilteredColimit.lean` | `CategoryTheory.ModuleCat.DerivedExtension.RelativeDiagram.Rooted.isRelativePerfectCategoryColimit` | `:= sorry` | pending; combines rooted object descent with the canonical Hom-colimit theorem |

`HomColimit` is deliberately `Nonempty (IsColimit ...)`: it keeps the declaration proposition-valued
while `homDiagram` itself contains the concrete stage Hom functor and target comparison maps.  The
universal-property witness is therefore not exposed as public computational data.

`stageHomFunctor` and `homDiagram` are deterministic structures. Their object and map fields are
explicit; any `sorryAx` reported by `#print axioms` is inherited only through the proposition-valued
identity, composition, and naturality fields listed above.
