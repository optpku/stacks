# API Rationale: Remark 15.96.5

| Recalled API | Design reason |
|---|---|
| `CochainComplex.BerthelotOgus.Int.Reduction.complex` | The eta complex reduced modulo `f` is concrete complex data that owns all subsequent maps. |
| `CochainComplex.BerthelotOgus.Int.Reduction.toCycles` | The divided map to cycles is exposed independently because it is one vertical arrow of the exact diagram. |
| `CochainComplex.BerthelotOgus.Int.Reduction.boundary` | The outgoing-boundary map is explicit data used in the left part of the diagram. |
| `CochainComplex.BerthelotOgus.Int.Reduction.previousBoundary` | Incoming boundaries require a separately oriented map and cannot be folded into the outgoing one. |
| `CochainComplex.BerthelotOgus.Int.Reduction.boundaryPair` | Pairing the two boundary maps gives the literal middle vertical map while preserving its components. |
| `CochainComplex.BerthelotOgus.Int.Reduction.boundaryDiagram_hasExactRows` | Exactness and commutativity are bundled as the Prop-valued theorem about the canonical diagram. |
| `CochainComplex.BerthelotOgus.Int.Reduction.toHomology` | The lower quotient-to-homology map is named concrete data used to identify the diagram's target. |

All complexes and arrows are explicit; regularity and torsion-freeness remain explicit witnesses
because they are attached to `f` and `K`. The noncomputable section only accesses canonical
homology data and creates no new choice or local instance.
