# API Rationale: Lemma 15.105.11

| Recalled API | Design reason |
|---|---|
| `Algebra.WeaklyEtale.of_tower` | The theorem transfers weakly-etale structure to the upper map of an algebra tower when both algebras are weakly etale over the common base. |

The owner uses the canonical tower and weakly-etale instances, avoiding a duplicate predicate for
relative structure.  No finite type or presentation hypothesis is needed.
