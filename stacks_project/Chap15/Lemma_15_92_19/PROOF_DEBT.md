# API Rationale: Lemma 15.92.19

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.KoszulLimit.isLE_zero_tfae_of_isDerivedComplete` | A three-way `TFAE` keeps the original object, derived quotient, and first Koszul stage symmetric and lets callers extract any implication without privileging one bridge. |

Derived completeness is the exact hypothesis that identifies the tower limit with the object. The
statement uses the canonical first stage and quotient, adding no arbitrary truncation or generator
ordering to the public surface.
