# API Rationale: Lemma 15.87.6

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.IsDerivedLimit.existsIso_of_proIso` | Noncanonical existence of an isomorphism between derived limits of pro-isomorphic towers. |
| `CategoryTheory.IsDerivedLimit` | Predicate recording an object, Milnor triangle, and stage projections as an explicit witness. |
| `CategoryTheory.Pro.lim` | Canonical pro-object associated to a sequential system. |

The theorem intentionally returns `Exists`; a pro-isomorphism does not determine a preferred
isomorphism between independently chosen derived-limit presentations.
