# Proof Debt: Global Dimension and Tor-Amplitude

| API | Design reason |
|---|---|
| `HasWeakDimensionLE.hasTorAmplitudeIn` | Transfers a weak-dimension bound to a derived object with a known cohomological interval. |
| `HasWeakDimensionLE.hasFiniteTorDimension_iff_bounded` | Identifies finite Tor dimension with boundedness when the ring has finite weak dimension. |
| `HasGlobalDimensionLE.hasTorDimensionLE` | Gives the module-level Tor-dimension bound implied by global dimension. |
| `HasGlobalDimensionLE.hasTorAmplitudeIn` | Provides the derived interval consequence directly. |
| `HasGlobalDimensionLE.hasFiniteTorDimension_iff_bounded` | Gives the global-dimension analogue of the weak-dimension characterization. |
| `DerivedCategory.HasTorAmplitudeIn.isZero_homology_of_not_mem` | Extracts ordinary homology vanishing outside a known Tor-amplitude interval. |

All six declarations in
`ReasLib/Algebra/Homology/DerivedCategory/TorAmplitude/GlobalDimension.lean`
have body exactly `:= sorry`. They are proposition-valued and select no resolutions or complexes.
