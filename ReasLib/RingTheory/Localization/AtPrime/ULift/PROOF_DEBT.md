# Universe-lifted prime-localization proof debt

This leaf transports ideals, prime localizations, and a distinguished point of
a prime fiber through `ULift.ringEquiv`.  All ideals, equivalences, and subtype
points are explicit data.  Deferred obligations are only primality,
lying-over, and computation propositions.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `ULift.comapIdeal` | 5/5 | Contracting along `ULift.ringEquiv` is the canonical ideal transport across a universe change.  It is an `abbrev` so downstream membership and comap formulas retain their definitional shape. |
| `ULift.comapIdeal_isPrime` | 5/5 | Primality is canonical under contraction by a ring equivalence and therefore belongs in typeclass search.  The explicit universe application only disambiguates which lift is meant; it adds no mathematical input. |
| `ULift.atPrimeEquiv` | 5/5 | Prime localization commutes with a ring equivalence.  Owning the resulting `RingEquiv` avoids repeating the `primeCompl` transport equality and gives completion code a stable datum to lift. |
| `ULift.atPrimeEquiv_apply_algebraMap` | 5/5 | This is the generator-level computation of the localization equivalence and is marked `simp` because it reduces a transported dense coefficient to its canonical image. |
| `ULift.atPrimeEquiv_apply` | 4/5 | Identifying the equivalence with `Localization.localRingHom` lets map-level localization arguments use the standard universal-property morphism without unfolding the equivalence constructor. |
| `ULift.comapIdeal_liesOver` | 5/5 | For an algebra map, the lifted contraction of an ambient prime lies over the lifted contraction to the base.  Keeping this as a proposition separates the fiber law from the point constructed from it. |
| `ULift.comapPrimeOver` | 5/5 | This is the concrete distinguished point in the lifted prime fiber.  The base prime is passed first to `Ideal.primesOver.mk` and the lifted source prime second, matching the mathematical direction of `LiesOver`. |
| `ULift.comapPrimeOver_asIdeal` | 5/5 | Consumers usually need the underlying prime ideal, so this simp specification hides the subtype constructor and its proof fields. |
| `ULift.comapPrimeOver_under_eq` | 5/5 | This exposes the defining contraction equation of the fiber point and avoids reconstructing the temporary lifted algebra instance downstream. |

The `ULift.algebra'` instance is intentionally local: Mathlib does not install
it globally, and the fiber construction needs the precise action between the
two chosen lifts.  The universe arguments `.{u, v}` and `.{v, u}` are explicit
only where both lifts inhabit the same resulting universe and elaboration
would otherwise be ambiguous.  No finite, Noetherian, or integral hypothesis
is introduced.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/Localization/AtPrime/ULift.lean` | `ULift.atPrimeEquiv_apply_algebraMap` | `:= sorry` | pending |
| `ReasLib/RingTheory/Localization/AtPrime/ULift.lean` | `ULift.atPrimeEquiv_apply` | `:= sorry` | pending |
| `ReasLib/RingTheory/Localization/AtPrime/ULift.lean` | `ULift.comapIdeal_liesOver` | `:= sorry` | pending |
| `ReasLib/RingTheory/Localization/AtPrime/ULift.lean` | `ULift.comapPrimeOver_asIdeal` | `:= sorry` | pending |
| `ReasLib/RingTheory/Localization/AtPrime/ULift.lean` | `ULift.comapPrimeOver_under_eq` | `:= sorry` | pending |

`ULift.atPrimeEquiv` is constructed from
`IsLocalization.ringEquivOfRingEquiv` and its axioms contain no `sorryAx`.
`ULift.comapPrimeOver` is an explicit `Ideal.primesOver` subtype point; its
`sorryAx` is inherited only from the proposition-valued `LiesOver` proof.
