# Lemma 15.51.2 integration

The chapter directly recalls the generic fiber criterion and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `FieldAlgebraProperty.fiber_tfae` | A single `List.TFAE` preserves the source's three formulations and lets callers choose whole fibers, all prime-local fibers, or maximal-local fibers without proliferating pairwise iff theorems. |
