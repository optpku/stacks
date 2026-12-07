# API Rationale: Lemma 15.83.3

| Recalled API | Design reason |
|---|---|
| `Algebra.isPseudoCoherentRingMap_of_finiteType_of_isNoetherianRing` | Packages the Noetherian finite-type criterion at the algebra-map boundary used by downstream towers. |

Noetherianity is confined to this sufficient criterion; the underlying pseudo-coherent ring-map
predicate remains available under weaker assumptions.
