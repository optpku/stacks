# Fibers of regular maps: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.Regular.isNoetherianRing_fiber` | Exposes the Noetherian consequence of geometric regularity without asking callers to unpack the regular-map class. |
| `RingHom.Regular.isReduced_fiber` | Exposes the reducedness consequence at the same fiber granularity. |

Both statements accept the regularity proof explicitly. This avoids installing
temporary `RingHom.Regular` instances when a caller only needs one consequence.
They require no additional Noetherian or nontrivial assumptions beyond those
already encoded by regularity and the canonical fiber construction.

## Exact proof-unit manifest

The following two declarations in `ReasLib/RingTheory/Regular/Fiber.lean` have
bodies exactly `:= sorry`:

1. `RingHom.Regular.isNoetherianRing_fiber`
2. `RingHom.Regular.isReduced_fiber`
