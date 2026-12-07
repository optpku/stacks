# API Rationale: Theorem 15.128.5

| Recalled API | Design reason |
|---|---|
| `Module.ClosedFiber.HasLocalFreeSummandRankGT` | The geometric condition is named as existence of a local free summand above a prescribed rank. |
| `Module.ClosedFiber.existsLinearEquivProdOfLocalFreeSummandRankGT` | Under that condition the module admits a product decomposition with the local free summand, returned as an existential linear equivalence. |
| `Module.ClosedFiber.hasLocalFreeSummandRankGT_iff_finrank_visible` | The condition is characterized by a pointwise lower bound on visible closed-fiber dimensions. |
| `Module.ClosedFiber.existsLinearEquivProdOfFinrankVisibleGTDimension` | The dimension-bound entry point gives the final decomposition without requiring callers to package the intermediate predicate. |

The local condition, its fiberwise numerical criterion, and the resulting global decomposition are
separate layers.  Complements and equivalences are noncanonical, so only their existence is public.
