# API Rationale: Lemma 15.82.2

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IsMPseudoCoherent.iff_restrictScalars_polynomialEvalZero` | Specialized restriction-of-scalars iff that packages both directions of the polynomial-evaluation comparison. |

The predicate namespace makes the result available by dot notation and avoids two one-way
wrappers with identical hypotheses.
