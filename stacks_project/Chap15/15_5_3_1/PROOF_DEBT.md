# API Rationale: Interlude 15.5.3.1

| Recalled API | Design reason |
|---|---|
| `ModuleCat.extendScalarsToPullback` | Compatible scalar extensions into the two legs assemble to a canonical module over the pullback. |
| `ModuleCat.extendScalarsCommSq` | The comparison square records compatibility of the two extended modules and their overlap maps. |

The assembled object and its coherence square are separate data, avoiding proof-local reconstruction
of tensor-product maps.
