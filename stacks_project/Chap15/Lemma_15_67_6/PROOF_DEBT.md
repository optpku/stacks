# Lemma 15.67.6 integration

This facade checks the flat-resolution owner interfaces and constructs no local resolution.

| Recalled API | Design reason |
|---|---|
| `ModuleCat.hasTorDimensionLE_iff_hasFiniteFlatResolutionLengthLE` | The equivalence connects the invariant Tor bound to the explicit recursive resolution predicate while keeping the natural length `d` visible. |
| `ModuleCat.hasTorDimensionLE_zero_iff_flat` | The sharp zero case is a dedicated bridge to canonical `Module.Flat`, avoiding a one-step resolution wrapper in basic flatness arguments. |
