# API Rationale: Lemma 15.101.11

| Recalled API | Design reason |
|---|---|
| `IadicFiniteModuleSystem.Ext.BaseChange.quotientBaseMap_compatibility` | The base-ring quotient maps are proved compatible once so every reduced module system uses the same cone equations. |
| `IadicFiniteModuleSystem.Ext.BaseChange.quotientCone` | The cone bundles all base maps and coherence, providing the categorical datum needed to evaluate varying-ring systems over the source. |
| `IadicFiniteModuleSystem.Ext.BaseChange.quotientBaseMap_factor` | The factorization formula makes the stage base map computationally available without unfolding the cone. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionModel.stageIdeal_eq_map_pow` | This ideal identity connects powers before and after flat base change and fixes the reduction ideal at each stage. |
| `IadicFiniteModuleSystem.Ext.BaseChange.quotientExtTower` | Quotients of ambient Ext form the fixed-base source tower of the comparison. |
| `IadicFiniteModuleSystem.Ext.BaseChange.reductionModule` | The reduced module is bundled over the exact varying quotient ring, retaining its correct scalar action. |
| `IadicFiniteModuleSystem.Ext.BaseChange.reductionExtStage` | The target stage computes Ext over the reduced ring and reduced modules rather than merely restricting ambient Ext. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionModel.homWindow` | A three-term Hom window isolates the finite portion of a chosen finite free resolution needed in one Ext degree. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionModel.extHomologyIso` | This isomorphism identifies Ext with the window homology while preserving the chosen resolution model explicitly. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionModel.tower` | Quotients of the Hom window are assembled into a strict sequential tower suitable for applying ideal-power homology results. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionModel.towerComparison` | The canonical tower map compares ambient Ext quotients with reduced window homology stage by stage. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionModel.limitComparison` | Passing the tower comparison to limits yields a canonical map before any inverse is chosen. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionModel.limitComparison_isIso` | Invertibility is stated separately so consumers can use the canonical map and its `IsIso` instance. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionModel.limitIsoOfFiniteTerms` | An explicit finite-Hom-window witness produces a selected limit isomorphism when its maps are needed. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionModel.limitIsoOfFiniteTerms_hom` | The forward-map equation ties that selected isomorphism back to the canonical limit comparison. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionModel.limitIso` | The finite-target specialization discharges the Hom-window finiteness proof for ordinary callers. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionModel.limitIso_hom` | Its forward-map formula preserves the same canonical orientation and avoids opaque isomorphism simplification. |
| `CategoryTheory.ShortComplex.IdealPower.finiteLimitIso` | The generic short-complex owner supplies the underlying finite-module limit theorem reused by the Ext model. |
| `CategoryTheory.ShortComplex.IdealPower.FiniteTerms.limitIso_hom` | This formula identifies the finite-terms isomorphism's forward map with the short-complex limit comparison. |
| `CategoryTheory.ShortComplex.IdealPower.finiteLimitIso_hom` | The finite-module convenience theorem carries the same map formula without requiring callers to build `FiniteTerms`. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionModel.reducedResolution` | Reduction of the chosen resolution is exposed as data so stagewise Ext identifications can use one coherent complex. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionModel.HomWindow.finiteTerms` | This theorem derives the exact short-complex finiteness hypothesis from the finite free resolution window. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionComparison` | The structure packages a chosen resolution together with its reduced stages, transitions, and limit comparison. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionComparison.stage` | A concrete target stage is exposed for evaluation and comparison with reduced Ext. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionComparison.step` | The varying-ring transition owns compatibility between adjacent reduced stages. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionComparison.stageIsomorphic` | The stage identification is choice-free at the property level and connects the model to the canonical reduced Ext group. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionComparison.towerOverA` | Restricting all stages to the source ring yields the fixed-base tower on which ordinary limits are formed. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionComparison.stepOverA` | The restricted transition formula permits direct verification of tower equations over the source ring. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionComparison.towerComparison` | The bundled comparison maps ambient Ext quotients into the resolution-indexed reduced tower. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionComparison.limitComparison` | The induced limit map is exposed independently of its invertibility proof. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionComparison.limitIso` | A selected isomorphism is available when later constructions need both directions explicitly. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionComparison.limitIso_hom` | The map equation ensures the selected isomorphism agrees with the canonical comparison. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionComparison.ofFiniteTerms` | This constructor builds comparison data from an explicit resolution and a verified finite Hom window. |
| `IadicFiniteModuleSystem.Ext.BaseChange.ResolutionComparison.ofResolution` | The convenience constructor derives finite terms from a finite free resolution, removing routine adapter work. |
| `typed specialization of IadicFiniteModuleSystem.Ext.BaseChange.existsReductionTowerComparison` | The source check records the existential varying-ring system, stage isomorphisms, and exact equation identifying the limit isomorphism's forward map. |

The base cone is independent of any resolution; the resolution model owns reusable homological
computations; `ResolutionComparison` retains concrete choices only for callers that need stages and
maps.  High-level existence is stated existentially so no finite free resolution is selected as
global data.  Map equations accompany every chosen isomorphism to preserve a canonical comparison
orientation.
