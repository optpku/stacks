# Lemma 15.30.5 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingTheory.Sequence.IsH1RegularOn.of_flat_of_isBaseChange` | Owns transport along an arbitrary module map satisfying the canonical `IsBaseChange` predicate. |
| `RingTheory.Sequence.IsH1RegularOn.of_flat` | Specializes that transport to the standard tensor-product base change. |
| `RingTheory.Sequence.IsKoszulRegularOn.of_flat_of_isBaseChange` | Gives the corresponding all-positive-homology transport at the same general interface. |
| `RingTheory.Sequence.IsKoszulRegularOn.of_flat` | Provides the textbook tensor-product form without repeated map construction. |

Flatness and scalar-tower structures remain canonical instances. The chapter
does not install a local scalar action or expose an implementation-specific
tensor comparison.
