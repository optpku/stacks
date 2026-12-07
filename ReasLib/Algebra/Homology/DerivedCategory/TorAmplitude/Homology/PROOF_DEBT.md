# Proof Debt: Homology Criteria for Tor-Amplitude

| API | Design reason |
|---|---|
| `hasTorAmplitudeIn_single_iff` | Is the atomic shift formula for a module placed in an arbitrary cohomological degree. |
| `HasTorAmplitudeIn.of_isGE_isLE_of_shiftedCohomology` | Is the primitive finite-support assembly theorem with explicit lower and upper support hypotheses. |
| `HasTorAmplitudeIn.of_bounded_of_shiftedCohomology` | Derives support bounds from a bounded object while retaining shifted cohomology intervals. |
| `HasTorAmplitudeIn.of_bounded_of_homology` | Accepts the more natural unshifted module intervals and performs endpoint translation. |
| `HasFiniteTorDimension.of_bounded_of_homology` | Collapses degreewise finite intervals to one interval over finite cohomological support. |

Proofs use single-object shifts and induction through truncation triangles. All five declarations in
`ReasLib/Algebra/Homology/DerivedCategory/TorAmplitude/Homology.lean`
have body exactly `:= sorry` and introduce no derived object or comparison map.
