# Definition 15.36.1 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `IsTopologicalRing` | Uses Mathlib's canonical continuity class for ring operations. |
| `IsTopologicalAddGroup` | Separates continuity of the additive group structure in the module formulation. |
| `ContinuousSMul` | Supplies continuity of scalar multiplication independently of additive continuity. |
| `ContinuousLinearMap` | Bundles linearity and continuity for topological-module homomorphisms. |
| `fun (phi : R ->+* S) => Continuous phi` | Represents topological-ring homomorphisms by the existing ring hom plus its continuity property, avoiding a duplicate bundled type. |
| `IsLinearTopology` | Uses the canonical neighborhood-basis predicate for submodules and ideals. |
| `TopologicalRing.Ideal.IsIdealOfDefinition` | Records openness and cofinality of ideal powers. |
| `TopologicalRing.IsPreadmissibleRing` | Bundles linear topology with existence of an ideal of definition. |
| `TopologicalRing.IsAdmissibleRing` | Adds separatedness and completeness to pre-admissibility. |
| `TopologicalRing.IsPreadicRing` | Records that the ambient topology is adic for some ideal, without completeness. |
| `TopologicalRing.IsAdicRing` | Adds adic completeness for a defining ideal. |

The ring hierarchy is Prop-valued; existential defining ideals are not exposed
as chosen data. Topological ring homomorphisms reuse `Continuous` rather than
introducing a chapter-specific structure, while module homomorphisms use
Mathlib's established `ContinuousLinearMap` bundle.
