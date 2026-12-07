# Lemma 15.36.5 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `ContinuousAddMonoidHom.isOpenMap_xor_exists_nowhereDense_image` | Packages the exact exclusive dichotomy between openness and a nowhere-dense image of an open additive subgroup. |

The map is already bundled as a continuous additive homomorphism, so continuity
is not repeated as a hypothesis. The target requires only separatedness; the
complete, countably based, linearly topologized assumptions stay on the source.
