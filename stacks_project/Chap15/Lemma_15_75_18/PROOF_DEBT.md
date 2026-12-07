# API Rationale: Lemma 15.75.18

| Recalled API | Design reason |
|---|---|
| `Perfect.FilteredColimit.exists_stage_of_isPerfect` | Object-level descent of a perfect object to one filtered stage. |
| `Perfect.FilteredColimit.homDiagram_isColimit` | Identifies the Hom diagram with its filtered colimit. |
| `Perfect.FilteredColimit.exists_stage_factorization_of_isPerfect` | Gives a stagewise factorization for a morphism out of a perfect object. |
| `Perfect.FilteredColimit.eventually_eq_of_stage_morphisms_with_equal_colimit_images_of_isPerfect` | Records eventual equality of stage morphisms whose colimit images agree, the needed uniqueness view. |

These APIs separate object descent, colimit computation, factorization, and eventual uniqueness.  The
chapter retains that decomposition instead of introducing a monolithic filtered-colimit theorem.
