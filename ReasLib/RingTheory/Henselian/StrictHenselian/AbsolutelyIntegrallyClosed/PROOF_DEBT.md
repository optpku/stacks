# Strict henselianity from absolute integral closedness: API design and proof debt

This leaf owns the canonical strict-henselian consequences of absolute integral closedness for
tag `0DCS`.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `IsAbsolutelyIntegrallyClosed.strictHenselianLocalRing` | 5/5 | Locality and absolute integral closedness canonically force henselianity and an algebraically closed residue field. The result is an instance because no caller choice is involved and downstream local-ring APIs consume `StrictHenselianLocalRing` through typeclass search. | `:= sorry` Prop-valued instance |
| `IsAbsolutelyIntegrallyClosed.localizationAtPrime_strictHenselian` | 5/5 | This is the source-facing prime-localization theorem. It composes the canonical `Localization.AtPrime` local-ring structure and localization preservation of absolute integral closedness with the preceding instance, avoiding repeated instance setup at every prime. | `:= sorry` |

The arbitrary local-ring instance is the reusable core; the localization theorem is deliberately
a thin specialization. The prime ideal `p` is explicit selected data, while `[p.IsPrime]` is the
canonical structural fact required by `Localization.AtPrime`. Neither declaration selects a
residue-field model, root, ring map, or equivalence. Any `sorryAx` in the structure audit is
confined to proposition-valued henselian and algebraic-closedness fields.

## Exact proof-unit manifest

Both deferred declarations are in
`ReasLib/RingTheory/Henselian/StrictHenselian/AbsolutelyIntegrallyClosed.lean` and have bodies
exactly `:= sorry`.

1. `IsAbsolutelyIntegrallyClosed.strictHenselianLocalRing` -- use splitting over the ring to lift
   residue roots and to prove that the residue field is algebraically closed.
2. `IsAbsolutelyIntegrallyClosed.localizationAtPrime_strictHenselian` -- infer absolute integral
   closedness and locality for the prime localization, then apply the canonical instance.
