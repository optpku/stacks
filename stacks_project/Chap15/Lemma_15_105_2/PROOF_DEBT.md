# API Rationale: Lemma 15.105.2

| Recalled API | Design reason |
|---|---|
| `Module.Flat.of_flat_base_and_flat_tensorSquareMultiplication` | The map-level theorem exposes the exact two flatness inputs needed to transport a module's flatness from the base to the algebra. |
| `Module.Flat.of_isWeaklyEtale` | The weakly-etale companion discharges tensor-square and algebra flatness through the canonical class. |

The primitive remains usable without installing weakly-etale structure; the specialization is the
ergonomic interface for the common typeclass-driven case.
