# Lemma 15.67.19 integration

This `066P` facade owns no module resolution, derived object, or proof body.

| Recalled API | Design reason |
|---|---|
| `HasGlobalDimensionLE.hasTorDimensionLE` | The module-level theorem turns the global-dimension bound into a uniform Tor-dimension bound without choosing resolutions. |
| `HasGlobalDimensionLE.hasTorAmplitudeIn` | The derived theorem preserves explicit cohomological endpoints, a stronger interface than merely asserting finite Tor dimension. |
| `HasGlobalDimensionLE.hasFiniteTorDimension_iff_bounded` | Under global dimension, finite Tor dimension is exactly boundedness; the iff is kept separate because it forgets any chosen interval. |
