# Integration Note: Definition 15.67.1

This source file is a tagged recall facade with no local proof or data definition.

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.HasTorAmplitudeIn` | Owns the fixed derived Tor-amplitude interval. |
| `DerivedCategory.HasFiniteTorDimension` | Names existence of some finite interval. |
| `ModuleCat.HasTorDimensionLE` | Encodes the module convention `[-d, 0]`. |
| `ModuleCat.HasFiniteTorDimension` | Names existence of a module Tor-dimension bound. |
| `DerivedTensor.hasTorAmplitudeIn_iff_homology` | Supplies the homology-vanishing interpretation behind the definition. |
| `HasTorAmplitudeIn.hasTorAmplitudeGE` | Exposes the lower endpoint without unfolding the interval predicate. |

All proof debt belongs to the TorAmplitude owner; this facade only records tag `0652`.
