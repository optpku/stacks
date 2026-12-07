# API Rationale: Lemma 15.83.4

| Recalled API | Design reason |
|---|---|
| `Algebra.instIsPerfectRingMapOfFlatOfFinitePresentation` | Canonical perfectness instance for a flat finitely presented algebra map. |

This implication is registered as an instance because its hypotheses are canonical typeclasses and
the conclusion is routinely needed by other APIs.  No chapter-local instance is introduced.
