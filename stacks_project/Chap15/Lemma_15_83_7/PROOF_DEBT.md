# API Rationale: Lemma 15.83.7

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.isMPseudoCoherentRelativeTo_iff_isMPseudoCoherent_of_isPseudoCoherentRingMap` | Bounded comparison between relative and absolute pseudo-coherence under the exact ring-map hypothesis. |
| `CategoryTheory.DerivedCategory.isPseudoCoherentRelativeTo_iff_isPseudoCoherent_of_isPseudoCoherentRingMap` | Unbounded comparison companion. |

The iff form supports both forgetting and recovering relative structure.  The pseudo-coherent-map
assumption is localized to this comparison and is not built into either base predicate.
