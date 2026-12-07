# Proof Debt: Tor-Amplitude and Scalar Extension

| API | Design reason |
|---|---|
| `HasTorAmplitudeIn.extension` | Gives unconditional forward preservation under derived scalar extension. |
| `HasTorAmplitudeIn.of_faithfullyFlat` | Isolates faithful-flat descent of a fixed interval. |
| `HasTorAmplitudeIn.iff_of_faithfullyFlat_baseChange` | Packages ascent and descent for the common `algebraMap` workflow. |
| `HasFiniteTorDimension.extension` | Preserves an existential interval without exposing its witnesses. |
| `HasTorAmplitudeIn.extension_iff_of_surjective_of_nilpotent_ker` | Records invariance of a fixed interval across a nilpotent quotient. |
| `HasFiniteTorDimension.extension_iff_of_surjective_of_nilpotent_ker` | Gives the corresponding interval-existence invariant. |

The fixed-interval theorems remain separate from finite Tor dimension because downstream code
often needs endpoint control. All six declarations in
`ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/TorAmplitude.lean`
have body exactly `:= sorry`; they own only propositions, not scalar-extension data.
