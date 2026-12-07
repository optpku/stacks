# API Rationale: Lemma 15.82.13

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IsMPseudoCoherentRelativeTo.extension_of_isPseudoCoherentRingMap` | Derived scalar extension along a pseudo-coherent ring map for the bounded predicate. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherentRelativeTo.extension_of_isPseudoCoherentRingMap` | Unbounded derived-extension companion. |

These methods belong to the relative predicate because the source complex supplies the property;
the ring-map hypothesis remains explicit and no derived-extension datum is duplicated.
