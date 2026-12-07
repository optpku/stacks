# Proof Debt: Tor-Amplitude Under Restriction of Scalars

| API | Design reason |
|---|---|
| `HasTorAmplitudeIn.restrictScalars_of_torDimensionLE` | Records the precise lower-endpoint loss `d` caused by restricting along a target module of Tor dimension at most `d`. |
| `HasTorAmplitudeIn.restrictScalars_of_flat` | Provides the sharp degree-zero specialization without forcing clients to rewrite flatness as Tor dimension zero. |

Both proposition-valued declarations in
`ReasLib/Algebra/Homology/DerivedCategory/TorAmplitude/Restriction.lean`
have body exactly `:= sorry`. Their proofs use the canonical restriction/tensor comparison; no
restriction functor or tensor morphism is chosen here.
