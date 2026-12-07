# API Rationale: Lemma 15.122.3

| Recalled API | Design reason |
|---|---|
| `ValuationRing.subsingletonPicardGroupGenericFiber_of_regularClosedFiber` | Regularity of the explicit closed fiber implies trivial Picard group of the explicit generic fiber over a valuation ring. |
| `CommRing.Pic` | The conclusion uses the canonical Picard-group carrier for invertible modules. |
| `IsRegularRing` | Closed-fiber regularity is expressed by the standard ring property, making the theorem independent of a presentation. |

The fibers are explicit tensor products so their algebra structures are unambiguous and reusable.
Picard triviality is a subsingleton conclusion; no generic-fiber line bundle is individually
trivialized by choice.
