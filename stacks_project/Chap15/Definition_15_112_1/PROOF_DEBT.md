# API Rationale: Definition 15.112.1

| Recalled API | Design reason |
|---|---|
| `IsExtensionOfDiscreteValuationRings` | The class packages the canonical local extension relation between two DVRs. |
| `IsExtensionOfDiscreteValuationRings.ramificationIndex` | The positive exponent of the mapped maximal ideal is canonical numeric data of the extension. |
| `IsExtensionOfDiscreteValuationRings.ramificationIndex_eq_iff` | The characterization relates that number to the exact ideal-power equality used in computations. |
| `IsExtensionOfDiscreteValuationRings.WeaklyUnramified` | Weak unramifiedness is the proposition that the ramification index is one. |
| `IsExtensionOfDiscreteValuationRings.residueDegree` | The residue degree is canonical extended numeric data of the induced residue extension. |
| `IsExtensionOfDiscreteValuationRings.residueDegree_eq_finrank` | Under finite-dimensionality, the abstract degree agrees with field finrank. |

The extension relation and weak-unramified property are classes; ramification and residue degrees are
canonical data derived from them.  Characterization theorems expose computational definitions without
forcing callers to unfold the owner structures.
