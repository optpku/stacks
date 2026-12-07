# API Rationale: Lemma 15.72.6

| Recalled API | Design reason |
|---|---|
| `Module.iterated` | Canonical complex-level tensor-to-iterated-Hom comparison. |
| `Module.iterated_natural_source` | Naturality in the tensor-factor complex. |
| `Module.iterated_natural_middle` | Contravariant middle-complex naturality. |
| `Module.iterated_natural_target` | Covariant target naturality. |
| `Module.Iterated.coordinate` | Raw signed nested-evaluation coordinate. |
| `Module.Iterated.component_tmul_apply` | Full component formula on a pure tensor and inner cochain. |
| `Module.Iterated.componentBlock` | Product of all outer projections at one tensor degree. |
| `Module.Iterated.componentBlock_π` | Projection formula for that block. |
| `Module.Iterated.block` | Raw coordinate block before inner projection, the right object for duality. |
| `Module.Iterated.block_isIso` | Finite-projective coordinate equivalence used by later bounded-support arguments. |

The fine-grained block API is recalled with the top-level map so later proofs need not unfold
totalizations or reconstruct product morphisms.
