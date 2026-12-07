# API Rationale: Example 15.101.10

| Recalled API | Design reason |
|---|---|
| `IadicFiniteModuleSystem.Ext.Nodal.Ring` | The nodal ring is owned as reusable data so every ambient and quotient computation shares one definition of `k[[x,y]]/(xy)`. |
| `IadicFiniteModuleSystem.Ext.Nodal.idealX` | The distinguished ideal is separate data because the counterexample depends on the asymmetric choice of the `x`-branch. |
| `IadicFiniteModuleSystem.Ext.Nodal.quotientModule` | The module `A/(y)` is bundled once with its canonical scalar structure for both Ext arguments. |
| `IadicFiniteModuleSystem.Ext.Nodal.ambientProjectiveResolution` | The explicit ambient resolution is the computational owner from which the Ext windows and formulas are derived. |
| `IadicFiniteModuleSystem.Ext.Nodal.ambientHomExt2Window` | The degree-two Hom window isolates the finite part of the ambient resolution needed for the Ext computation. |
| `IadicFiniteModuleSystem.Ext.Nodal.ambientExtComputation` | This package records the ambient differential calculation before specializing to a particular presentation of the homology quotient. |
| `IadicFiniteModuleSystem.Ext.Nodal.ambientExt2Window` | The simplified three-term window provides a small model for direct numerator and denominator calculations. |
| `IadicFiniteModuleSystem.Ext.Nodal.ambientWindowIso` | The explicit window isomorphism connects the resolution-derived and simplified models without identifying their data definitionally. |
| `IadicFiniteModuleSystem.Ext.Nodal.ambientWindowHomologyEquiv` | The induced linear homology equivalence is exposed because the final Ext result needs scalar-linear, not merely additive, transport. |
| `IadicFiniteModuleSystem.Ext.Nodal.yTorsion_quotientModule_eq_top` | The full `y`-torsion computation is the algebraic fact explaining the surviving ambient Ext class. |
| `IadicFiniteModuleSystem.Ext.Nodal.stageResolutionAtTwo` | Each ideal-power quotient receives an explicit degree-two resolution fragment used to prove reduced Ext vanishing. |
| `IadicFiniteModuleSystem.Ext.Nodal.stageExt2Window` | The reduced stage window presents the relevant differential at the exact quotient ring. |
| `IadicFiniteModuleSystem.Ext.Nodal.stageNumerator_quotientModule_eq_torsion` | The numerator formula rewrites reduced degree-two cycles as the stage torsion submodule. |
| `IadicFiniteModuleSystem.Ext.Nodal.stageExt2Window_quotientModule_exact` | Exactness is the invariant stage statement that forces the reduced Ext group to vanish. |
| `IadicFiniteModuleSystem.Ext.Nodal.ext2Formula` | The torsion quotient formula abstracts the ambient Ext computation from the final field-specific simplification. |
| `IadicFiniteModuleSystem.Ext.Nodal.ext2EquivBase` | The base-field equivalence is the concrete algebraic conclusion used to exhibit nonzero ambient Ext. |
| `typed specialization of IadicFiniteModuleSystem.Ext.Nodal.ext2Counterexample` | The typed source check records uniformly over fields that ambient degree-two Ext is linearly equivalent to the field. |
| `typed specialization of IadicFiniteModuleSystem.Ext.Nodal.stageExt2IsZero` | The companion check records vanishing at every positive quotient stage as categorical `IsZero`, avoiding any chosen trivialization. |

The owner exposes the resolution and window layers because they are independently useful for
checking the counterexample and for later variants.  Isomorphisms and homology equivalences transport
between models without collapsing distinct constructions.  The final two statements use
choice-free `LinearEquiv`/`IsZero` conclusions and keep the field and positive stage explicit.
