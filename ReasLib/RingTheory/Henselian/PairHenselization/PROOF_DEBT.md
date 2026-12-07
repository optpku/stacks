# Proof debt: pair henselizations of G-rings

## API design

| Declaration | API reason |
|---|---|
| `IsPairHenselization.isGRing` | The result is namespaced by the structural hypothesis it consumes.  `IsGRing B` and `IsPairHenselization B J A I` are canonical instances, but the theorem is not registered as a global `IsGRing A` instance because the base pair is not recoverable from `A`. |
| `IsPairHenselization.AdicCompletion.regularMap` | This companion exposes the completion-map conclusion needed by tag `0AH5` without requiring callers to manually install the preceding G-ring theorem as an instance. |

The base and target may live in different universes.  The ideals remain implicit because they are
already determined by the `IsPairHenselization` instance at use sites.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `IsPairHenselization.isGRing` | `ReasLib/RingTheory/Henselian/PairHenselization/GRing.lean` | Transfer the G-ring property through pair henselization. |
| `IsPairHenselization.AdicCompletion.regularMap` | `ReasLib/RingTheory/Henselian/PairHenselization/GRing.lean` | Apply the adic-completion regularity theorem after installing the pair-henselization G-ring fact. |

