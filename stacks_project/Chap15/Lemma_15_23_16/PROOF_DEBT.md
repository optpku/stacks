# Lemma 15.23.16 API rationale

This entry recalls two consequences of finite reflexivity and adds no proof
unit.

| Recalled API | Design reason |
| --- | --- |
| `Module.IsReflexive.moduleDepth_localizationAtPrime_ge_two` | The local depth theorem is available independently of a global `S2` assumption. |
| `Module.IsReflexive.instSerreConditionSTwo` | The global module `S2` conclusion is canonical structure once the ring and module properties are fixed, so it is an instance. |

The first theorem keeps the selected prime and its depth evidence explicit;
the second uses only canonical typeclass inputs.
