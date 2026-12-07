# Lemma 15.23.11 API rationale

This entry only recalls canonical owner declarations.

| Recalled API | Design reason |
| --- | --- |
| `LinearMap.instSerreConditionSOneOfCodomain` | `S1` for the Hom module is canonical structure and is therefore exposed as an instance. |
| `LinearMap.instSerreConditionSTwoOfCodomain` | The independent `S2` instance avoids deriving it through a stronger conjunction. |
| `LinearMap.isTorsionFree_and_serreConditionSTwo_of_codomain` | The domain-specific combined view is retained because reflexivity consumers need both clauses together. |
| `LinearMap.instIsTorsionFree` | Torsion-freeness itself remains owned by the upstream generic Hom instance rather than duplicated here. |

No proof units are declared in the chapter file.
