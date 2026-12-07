# API Rationale: 15.91.16.3

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.FormalGluing.Single.BaseChange.leftMap` | The left map is named concrete data because base-change naturality and injectivity can be used independently of the full sequence. |
| `LocalizedModule.Away.FormalGluing.Single.BaseChange.rightMap` | The right map to the localized quotient is independently reusable for range and surjectivity arguments. |
| `LocalizedModule.Away.FormalGluing.Single.BaseChange.sequence` | Packaging the two maps produces the literal base-changed short-complex object and centralizes its zero-composite law. |
| `LocalizedModule.Away.FormalGluing.Single.BaseChange.sequence_shortExact_of_glueingPair` | This is the Prop-valued exactness layer; the glueing-pair condition is exactly the ring hypothesis required. |

The `BaseChange` namespace signals the changed scalar ring and prevents collisions with the
unbased `H0` sequence. Concrete maps are defined independently of the proof that the packaged
sequence is short exact.
