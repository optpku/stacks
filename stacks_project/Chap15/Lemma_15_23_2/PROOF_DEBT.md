# Lemma 15.23.2 API rationale

This entry only recalls owner declarations and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Module.IsReflexive.to_isTorsionFree` | Reflexivity-to-torsion-freeness is canonical upstream class API, not a chapter-specific theorem. |
| `Module.Dual.eval_ker_isTorsion` | The kernel clause is atomic and can be consumed without constructing a cokernel. |
| `Module.Dual.eval_cokernel_isTorsion` | The cokernel is the canonical quotient by `eval.range`, avoiding an existential model. |
| `Module.Dual.eval_injective_iff_isTorsionFree` | The iff is the reusable characterization behind the source's third clause. |

The three owner theorems retain only domain and finite-module assumptions; no
Noetherian hypothesis is introduced at the chapter boundary.
