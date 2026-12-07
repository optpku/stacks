# Proof Debt: Perfect Maps and Tor Dimension

| API | Proof route |
|---|---|
| `RingHom.isPerfectRingMap_iff_isPseudoCoherentRingMap_and_hasFiniteTorDimension` | Reuse the canonical class characterization `RingHom.isPerfectRingMap_iff`. |
| `RingHom.IsPerfectRingMap.hasFiniteTorDimension` | Project the finite-Tor component of perfectness. |
| `RingHom.IsPerfectRingMap.of_isPseudoCoherentRingMap_of_hasFiniteTorDimension` | Construct perfectness from its two canonical components. |
| `Algebra.isPerfectRingMap_iff_isPseudoCoherentRingMap_and_hasFiniteTorDimension` | Specialize the intrinsic characterization to the algebra map. |
| `Algebra.hasFiniteTorDimension_of_isPerfectRingMap` | Specialize the intrinsic finite-Tor projection to the algebra map. |

All five declarations are proposition-valued characterization or projection APIs. The underlying
Tor-dimension predicate is owned by `ReasLib.RingTheory.RingHom.TorDimension`.
