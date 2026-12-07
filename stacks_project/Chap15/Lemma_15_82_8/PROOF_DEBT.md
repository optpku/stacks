# API Rationale: Lemma 15.82.8

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IsMPseudoCoherentRelativeTo.summands_of_biprod` | Packages closure of bounded relative pseudo-coherence under both retracts of a biproduct. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherentRelativeTo.summands_of_biprod` | Unbounded retract-closure companion. |

Returning the two summand facts together keeps the biproduct decomposition symmetric and avoids
separate left/right projection APIs.
