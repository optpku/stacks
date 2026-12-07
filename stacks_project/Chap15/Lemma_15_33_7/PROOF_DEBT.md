# Lemma 15.33.7 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingHom.IsFilteredColimitOfLocalCompleteIntersection` | Uses the standard categorical `MorphismProperty.ind` predicate rather than a chapter-specific colimit encoding. |
| `presentation_jacobi_zariski_exact_sequence_with_zero_left_of_isFilteredColimitOfLocalCompleteIntersection` | Recalls the bundled conclusion produced by one filtered-colimit argument. |
| `presentationJacobiZariskiLeftSequence_injective_f_of_filteredColimitOfLci` | Makes source clause (1) independently consumable. |
| `presentationJacobiZariskiLeftSequence_exact_of_filteredColimitOfLci` | Makes source clause (2) independently consumable. |

The predicate carries no selected filtered diagram or colimit witness in data;
the chapter merely exposes the intrinsic owner and its two atomic consequences.
