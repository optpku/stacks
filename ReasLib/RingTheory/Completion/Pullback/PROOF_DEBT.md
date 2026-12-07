# Complete Noetherian pullbacks: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `SurjectiveRingPullbackSituation.bprime_isCompleteLocalRing_of_surjective` | Exposes completeness and locality of the canonical pullback carrier as one reusable instance-valued conclusion. |
| `SurjectiveRingPullbackSituation.bprime_isNoetherianRing_of_surjective` | Keeps Noetherianity separate so consumers can request only the finiteness property they need. |

The pullback situation owns its maps and carrier, so the API takes that object
instead of repeating a raw subtype construction. Surjectivity of `toA` remains
an explicit proof because it is a property of this particular situation;
`Nontrivial R` is an instance because it is canonical ambient structure on the
common quotient.

The two conclusions are separate rather than bundled into a conjunction: both
are typeclasses used independently by downstream inference.

## Exact proof-unit manifest

The following two declarations in
`ReasLib/RingTheory/Completion/Pullback.lean` have bodies exactly `:= sorry`:

1. `SurjectiveRingPullbackSituation.bprime_isCompleteLocalRing_of_surjective`
2. `SurjectiveRingPullbackSituation.bprime_isNoetherianRing_of_surjective`
