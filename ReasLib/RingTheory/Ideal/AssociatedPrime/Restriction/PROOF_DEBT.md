# API rationale: restriction of scalars

| API | Design reason |
| --- | --- |
| `associatedPrimesOfModule.Restriction.eq_image_comap` | The exact-annihilator set is the source owner and restriction is the operation, so the canonical name is nested under both. The Noetherian assumption stays on the larger scalar ring, exactly where equality of exact and radical association is available. |
| `associatedPrimes.Restriction.eq_image_comap` | This is the parallel Mathlib radical-owner view, allowing downstream results that already use `associatedPrimes` to avoid converting to the exact set. |

The scalar tower and both module structures are mathematically necessary and remain explicit typeclass inputs; no local instances or witness packages are introduced by this leaf.
