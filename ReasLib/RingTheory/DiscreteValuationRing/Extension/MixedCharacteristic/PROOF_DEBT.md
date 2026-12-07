# Proof debt: mixed-characteristic DVR extensions

This leaf separates the canonical localized-integer map and numerical invariant from the
proposition-valued facts needed to make them part of the DVR-extension API.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `IsLocalRing.selfIsLocalizationPrimeCompl` | Canonical self-localization instance at the complement of the unique maximal ideal. | `:= sorry` proposition-valued instance |
| `DVR.MixedCharacteristic.mixedCharZero_iff_fractionRing_charZero_and_residueField_charP` | Source-facing criterion connecting Mathlib's `MixedCharZero` owner to the fraction and residue fields of a DVR. | `:= sorry` proposition |
| `DVR.MixedCharacteristic.integerPrimeIdealIsPrime` | Canonical primality fact required by `Localization.AtPrime`. | `:= sorry` proposition-valued instance |
| `DVR.MixedCharacteristic.integerPrimeLocalizationIsDVR` | Canonical DVR structure on `ℤ_(p)`. | `:= sorry` proposition-valued instance |
| `DVR.MixedCharacteristic.integerPrimeIdeal_eq_comap_maximalIdeal` | Identifies the source prime with the contraction of the target maximal ideal, fixing the localized map without an arbitrary choice. | `:= sorry` proposition |
| `DVR.MixedCharacteristic.integerPrimeLocalizationIsExtension` | Packages locality and injectivity of the explicit localized-integer algebra map as the canonical DVR-extension instance. | `:= sorry` proposition-valued instance |

## Proof-unit manifest

1. `IsLocalRing.selfIsLocalizationPrimeCompl` --
   `ReasLib/RingTheory/DiscreteValuationRing/Extension/MixedCharacteristic.lean` -- apply
   `IsLocalization.self` to the units outside the maximal ideal.
2. `DVR.MixedCharacteristic.mixedCharZero_iff_fractionRing_charZero_and_residueField_charP` --
   same file -- use `MixedCharZero.reduce_to_maximal_ideal`, fraction-ring injectivity, and the
   canonical residue-field quotient.
3. `DVR.MixedCharacteristic.integerPrimeIdealIsPrime` -- same file -- reduce to primality of the
   integer `p` via `Ideal.span_singleton_prime` and `Int.prime_iff_natAbs_prime`.
4. `DVR.MixedCharacteristic.integerPrimeLocalizationIsDVR` -- same file -- apply the localization
   of a Dedekind domain at a nonzero prime theorem to `ℤ`.
5. `DVR.MixedCharacteristic.integerPrimeIdeal_eq_comap_maximalIdeal` -- same file -- compare
   ideal membership with vanishing in `ResidueField A` using `CharP.intCast_eq_zero_iff`.
6. `DVR.MixedCharacteristic.integerPrimeLocalizationIsExtension` -- same file -- compose locality
   of `Localization.localRingHom` with the localization equivalence and prove injectivity through
   `IsLocalization.map_injective_of_injective'`.

## Data audit

`integerPrimeIdeal` is the explicit principal ideal `(p)`.  `integerPrimeLocalizationMap` is the
explicit composite of `Localization.localRingHom` with `Localization.algEquiv`, its algebra
structure is `RingHom.toAlgebra`, and `absoluteRamificationIndex` directly calls the existing
`ramificationIndex` owner.  No non-Prop carrier, map, algebra operation, or numerical value is
replaced by `sorry`; deferred equality and instance arguments are proposition-valued.
