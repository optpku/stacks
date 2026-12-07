# API Rationale: Remark 15.101.9

| Recalled API | Design reason |
|---|---|
| `typed specialization of IadicFiniteModuleSystem.Ext.extReductionSystem` | The typed check records the exact Noetherian, finiteness, smallness, ideal, module, and Ext-degree parameters of the reduced system. |
| `typed specialization of IadicFiniteModuleSystem.Ext.existsComparisonRepresentative` | The specialization makes explicit that the comparison representative comes with a uniform torsion bound, not merely a family of maps. |
| `IadicFiniteModuleSystem.Ext.CrossIndex.source` | The cross-index source is bundled as a source-ring module because the larger-stage module generally has no valid smaller quotient-ring action. |
| `IadicFiniteModuleSystem.Ext.CrossIndex.target` | The corresponding target quotient isolates the smaller-stage group modulo the common torsion obstruction. |
| `IadicFiniteModuleSystem.Ext.CrossIndex.denominator_map_subtype` | The denominator formula connects the bundled quotient source to the ambient ideal-power submodule used in the textbook expression. |
| `IadicFiniteModuleSystem.Ext.existsCrossIndexComparison` | The existential theorem supplies the source-facing family of sufficiently separated cross-index maps without choosing it globally. |
| `IadicFiniteModuleSystem.Ext.CrossIndexComparison` | The structure bundles an explicit exponent, admissibility range, maps, and coherence when downstream work needs concrete comparison data. |
| `IadicFiniteModuleSystem.Ext.CrossIndexComparison.map` | The pointwise map is separately exposed for kernel, cokernel, and representative calculations. |
| `IadicFiniteModuleSystem.Ext.CrossIndexComparison.ofMaps` | The constructor packages a verified family of maps into the reusable comparison structure. |
| `IadicFiniteModuleSystem.Ext.CrossIndexComparison.HasUniformTorsionBound` | The predicate records one exponent annihilating every admissible kernel and cokernel, the invariant content of the weak comparison. |
| `IadicFiniteModuleSystem.Ext.extQuotientSystem_isomorphic_extReductionSystem` | The quotient-category isomorphism is the canonical object-level conclusion independent of all cross-index choices. |

The quotient-category representative is the canonical owner, while `CrossIndexComparison` is an
auxiliary explicit package for arguments that need formulas.  Source and target are intentionally
modules over the ambient ring; assigning a smaller quotient-ring action to a larger-stage reduction
would be ill-typed.  Existential conclusions avoid installing arbitrary comparison families.
