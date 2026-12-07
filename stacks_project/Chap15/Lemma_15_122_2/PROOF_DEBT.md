# API Rationale: Lemma 15.122.2

| Recalled API | Design reason |
|---|---|
| `IsRegularLocalRing.uniqueFactorizationMonoid` | A regular local ring canonically receives the UFD factorization structure used throughout divisor and Picard arguments. |
| `UniqueFactorizationMonoid` | The standard Mathlib class is the target, avoiding a chapter-specific factoriality predicate. |

The theorem is an instance-producing structural result.  It does not select irreducible
factorizations as data; uniqueness and existence remain encapsulated by the canonical class.
