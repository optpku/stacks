# API Rationale: Lemma 15.105.6

| Recalled API | Design reason |
|---|---|
| `typed field specialization of isAbsolutelyFlatRing_pi` | The source check records that an arbitrary product of fields is absolutely flat, without a finiteness hypothesis on the index. |
| `IsAbsolutelyFlatRing.instPi` | The canonical product instance is more general and lets typeclass inference propagate absolute flatness from every factor. |

The theorem-shaped specialization documents the textbook case, while the instance is the reusable
owner.  No product decomposition or choice of inverses is exported.
