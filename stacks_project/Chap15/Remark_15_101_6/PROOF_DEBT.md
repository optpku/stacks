# API Rationale: Remark 15.101.6

| Recalled API | Design reason |
|---|---|
| `IadicFiniteModuleSystem.stageRing` | The exact positive-power quotient ring fixes the base of every stage and centralizes the `n + 1` indexing convention. |
| `IadicFiniteModuleSystem` | The object structure bundles compatible finite modules over all stage rings without selecting morphism representatives. |
| `IadicFiniteModuleSystem.stageIdeal` | The mapped ideal at a stage is exposed because torsion bounds and promoted maps are stated in its powers. |
| `IadicFiniteModuleSystem.stageIdeal_pow_eq_map` | This bridge relates powers after quotienting to mapped powers, preventing repeated ideal-map algebra in transition proofs. |
| `IadicFiniteModuleSystem.powerSubmodule` | The canonical ideal-power part of a stage module is reusable data for torsion quotients and bounds. |
| `IadicFiniteModuleSystem.isTorsionByStageIdealPower_iff` | The predicate-level characterization turns stage-ideal torsion into an explicit power annihilation statement. |
| `IadicFiniteModuleSystem.isTorsionByStageIdealPower_iff_torsionBySet_eq_top` | The top-torsion-submodule view integrates the same condition with Mathlib's torsion API. |
| `IadicFiniteModuleSystem.torsionQuotient` | The quotient by bounded torsion is canonical stage data used by cross-index comparisons. |
| `IadicFiniteModuleSystem.HomRepresentative` | Morphisms are first represented by shifted compatible stage maps because quotient-category equality is eventual rather than pointwise. |
| `IadicFiniteModuleSystem.HomRepresentative.quotientPowerMap` | This constructor supplies the canonical map induced by passage to a higher ideal-power quotient. |
| `IadicFiniteModuleSystem.HomRepresentative.successor` | Successor promotion changes the representative's shift while preserving the induced quotient morphism. |
| `IadicFiniteModuleSystem.HomRepresentative.promotedLift` | The promoted lift packages a stage map at a common larger index, the basic operation behind eventual comparison. |
| `IadicFiniteModuleSystem.HomRepresentative.comp` | Representative composition owns the shift arithmetic and compatibility proofs needed before quotienting. |
| `IadicFiniteModuleSystem.HomRepresentative.relation` | The eventual-equality relation is explicit so the quotient category identifies precisely the intended representatives. |
| `IadicFiniteModuleSystem.Category` | The category is the invariant quotient of representatives and is the correct owner for categorical isomorphism statements. |
| `IadicFiniteModuleSystem.Category.quotient` | The quotient functor is exposed to transport concrete representative constructions into the category. |
| `IadicFiniteModuleSystem.Category.quotient_obj_as` | This object formula controls the presentation of quotient objects without forcing callers to unfold the quotient category. |
| `IadicFiniteModuleSystem.Category.quotient_map_eq_iff` | Equality of quotient morphisms is reduced to the representative relation, enabling concrete verification of categorical equations. |

The three layers are intentional: stage algebra supplies computations, representatives retain
constructive maps and shift data, and the quotient category removes noncanonical choices.  Promoting
all stage facts directly to categorical definitions would obscure the eventual relation and make
kernel/cokernel bounds unusable.
