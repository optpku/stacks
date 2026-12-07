# Proof Debt: Relative Tor Amplitude

| API | Design reason |
|---|---|
| `hasFiniteTorDimensionAlong_iff` | Unpacks finite Tor dimension after derived restriction into an interval. |
| `hasFiniteTorDimensionOver_iff` | Gives the algebra-map specialization of the interval characterization. |
| `HasTorAmplitudeGEAlong.isGE` | Reflects a lower cohomological bound through restriction of scalars. |
| `HasTorAmplitudeLEAlong.isLE` | Reflects an upper cohomological bound through restriction of scalars. |
| `HasTorAmplitudeGEOver.isGE` | Gives the algebra-map lower-bound specialization. |
| `HasTorAmplitudeLEOver.isLE` | Gives the algebra-map upper-bound specialization. |

All six deferred declarations in
`ReasLib/Algebra/Homology/DerivedCategory/TorAmplitude/Relative.lean` are
proposition-valued.  The relative predicates are transparent abbreviations of the canonical
absolute predicates after derived restriction of scalars; no restriction functor or interval is
chosen by a deferred declaration.
