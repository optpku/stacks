# Lemma 15.23.5 API rationale

This entry recalls two owner layers and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Module.IsReflexive.of_exact_of_range_torsionFree` | The canonical core asks only that the represented quotient `g.range` be torsion-free and that the middle module be finite. |
| `Module.IsReflexive.of_exact_of_torsionFree` | The source-facing specialization accepts a conventional finite torsion-free target and hides the range transfer. |

Exactness and injectivity remain explicit propositions because they describe the
particular maps, while reflexivity and torsion-freeness of fixed modules remain
canonical typeclass inputs.
