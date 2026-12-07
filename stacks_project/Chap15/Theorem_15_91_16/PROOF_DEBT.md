# API Rationale: Theorem 15.91.16

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.FormalGluing.Single.glueableProperty` | The full subcategory is defined by the exact module glueability predicate, separating object selection from the functor that follows. |
| `LocalizedModule.Away.FormalGluing.Single.glueableFunctor` | Restricting formal glueing to the full subcategory is concrete categorical data and gives a stable functor for downstream equivalence APIs. |
| `LocalizedModule.Away.FormalGluing.Single.glueableFunctor_isEquivalence` | Equivalence is supplied as a property of the canonical functor, allowing category theory to construct and use quasi-inverses without choosing chapter-local data. |

This three-layer design keeps the predicate, functor, and equivalence proof distinct. The functor is
auditable concrete data; only its `IsEquivalence` proof is propositional. The generic owner uses a
glueing-pair hypothesis and does not lock the theorem to principal-adic completions.
