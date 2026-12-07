# API Rationale: Lemma 15.82.1

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.DerivedExtension.Polynomial.evalZero_selfIntersection` | Canonical derived scalar-extension computation for evaluation at zero, kept with the polynomial extension machinery rather than tied to pseudo-coherence. |

The owner exposes the isomorphism itself, so later arguments may use the self-intersection formula
without importing this chapter facade.
