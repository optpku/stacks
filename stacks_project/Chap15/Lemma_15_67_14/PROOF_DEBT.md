# Lemma 15.67.14 integration

This `066M` facade owns no resolution or proof.

| Recalled API | Design reason |
|---|---|
| `ModuleCat.HasTorDimensionLE.extendScalars` | The invariant theorem preserves the Tor-dimension bound directly and is the preferred interface when no resolution witness is being manipulated. |
| `ModuleCat.HasFiniteFlatResolutionLengthLE.extendScalars` | The explicit resolution-length theorem retains construction-level information and avoids converting through the invariant predicate when a resolution is already available. |
