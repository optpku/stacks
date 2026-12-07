# Lemma 15.50.9 integration

The chapter is now a recall facade and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `IsCompleteLocalRing.polynomial_formalFiber_isGeometricallyRegular` | Preserves the exact complete-local-domain, characteristic, and nonzero prime-pair hypotheses of the source instead of replacing them with a broader but less informative whole-ring conclusion. |
| `IsGRing.of_finiteType` | Exposes the reusable permanence step used to make the polynomial algebra a G-ring; keeping it separate avoids duplicating finite-type transfer in the specialized owner. |
