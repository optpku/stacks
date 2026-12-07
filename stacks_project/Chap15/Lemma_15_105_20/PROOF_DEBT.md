# API Rationale: Lemma 15.105.20

| Recalled API | Design reason |
|---|---|
| `FractionRing.exists_pullback_with_weakDimensionLE_one` | The existential theorem returns one coherent cartesian presentation whose valuation-product corner has weak dimension at most one. |

All witnesses of the pullback square are returned together so their compatibility cannot be lost by
splitting existence statements.  The selected valuation subrings are proof data and are intentionally
absent from the public surface; the owner only exposes the invariant square and weak-dimension facts.
