# Definition 15.41.1 API rationale

This file is a declaration-free recall facade for the shared `RingHom.Regular` API and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `RingHom.Regular` | Keeps regularity on explicit ring homomorphisms, making it composable before or without choosing an `Algebra` instance. |
| `RingHom.Regular.iff_flat_and_geometricallyRegular_fiber` | Exposes the two defining clauses as a rewrite theorem while leaving the class itself inference-friendly. |
| `RingHom.Regular.isRegularRing_fiber` | Gives the strongest intrinsic regularity conclusion for each canonical residue-field fiber. |
| `RingHom.Regular.isReduced_fiber` | Provides the weaker reduced-fiber consequence directly, avoiding a Noetherian regular-ring detour when only reducedness is needed. |
| `RingHom.Regular.instId` | Installs regularity of identity maps as a canonical base case for composition. |
| `RingHom.Regular.instAlgebraMap` | Makes the structure map of a regular algebra inferable without an explicit conversion theorem at every use. |
| `Algebra.isGeometricallyRegular_of_algEquiv` | Transports geometric regularity across a canonical algebra equivalence, keeping fiber-model changes outside the core predicate. |

The facade consolidates former duplicate chapter fragments. It introduces no parallel algebra-only
predicate, fiber model, or local instance.
