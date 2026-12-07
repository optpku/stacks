# API Rationale: Lemma 15.87.15

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ShortComplex.ShortExact.MittagLeffler.middle_of_left_right` | Neutral abelian-category closure theorem for the middle term of a short exact sequence. |
| `CategoryTheory.SequentialInverseSystem.IsMittagLeffler` | Canonical eventual-image-stability predicate used by the closure theorem. |

The result is category-generic; the abelian-group chapter statement is only a specialization and
does not merit a duplicate local predicate.
