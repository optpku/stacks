# API Rationale: Definition 15.84.1

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IsPerfectOver` | Intrinsic relative-perfect predicate combining pseudo-coherence over the algebra with finite Tor dimension over the base. |

The predicate is defined for every commutative algebra.  Flatness and finite presentation belong
only to the later preservation and recognition theorems, so the root API does not overconstrain
callers.
