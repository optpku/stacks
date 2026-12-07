# API Rationale: Lemma 15.73.1

| Recalled API | Design reason |
|---|---|
| `ExactPairing.left_finiteProjective` | Generic commutative-ring consequence for the first member of an explicit exact pairing. |
| `ExactPairing.right_finiteProjective` | Symmetric consequence for the second member. |
| `ExactPairing.moduleDualIso` | Canonical comparison between a chosen left dual and `Module.Dual`. |
| `ExactPairing.fromModuleDual` | Explicit coevaluation-side comparison map. |
| `ExactPairing.fromModuleDual_apply` | Element-level coevaluation formula used in the source statement. |
| `ExactPairing.toModuleDual` | Explicit evaluation-side inverse comparison map. |
| `ExactPairing.toModuleDual_apply` | Pure-tensor evaluation formula. |

The chapter is a direct module specialization and therefore defines no second duality map.
