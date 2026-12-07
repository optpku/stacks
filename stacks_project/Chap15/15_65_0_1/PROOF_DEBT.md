# 15.65.0.1 integration

| Recalled API | Design reason |
|---|---|
| `Module.Finite.iff_exists_surjective_free` | Uses the canonical finite-free-cover characterization for the length-zero case. |
| `Module.HasLengthFiniteFreeResolution` | Reuses the recursive module-theoretic resolution-length owner. |
| `Module.hasLengthFiniteFreeResolution_succ_iff` | Exposes the successor decomposition without unfolding the recursive definition. |

The chapter facade has no proof unit and introduces no chosen resolution.
