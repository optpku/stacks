# API Rationale: Lemma 15.105.4

| Recalled API | Design reason |
|---|---|
| `hasWeakDimensionLE_of_isWeaklyEtale` | The implication accepts weakly-etale evidence explicitly and returns the canonical target weak-dimension class at the same bound. |

The source bound is an ambient instance because it is a canonical ring property; the weakly-etale
hypothesis is explicit so the theorem can be used without temporarily installing an algebra
instance.  No larger bound or finiteness condition is introduced.
