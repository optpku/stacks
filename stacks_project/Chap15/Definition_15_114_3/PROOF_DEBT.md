# API Rationale: Definition 15.114.3

| Recalled API | Design reason |
|---|---|
| `DVR.MixedCharacteristic.mixedCharZero_iff_fractionRing_charZero_and_residueField_charP` | The criterion relates the canonical `MixedCharZero` predicate to the fraction- and residue-field formulation in the text, avoiding a second mixed-characteristic class. |
| `DVR.MixedCharacteristic.integerPrimeLocalizationMap` | The map from the localization of the integers at the residue prime is canonical comparison data and is owned with the DVR extension infrastructure. |
| `DVR.MixedCharacteristic.integerPrimeLocalizationIsExtension` | The extension property is separated from the map so callers can use the concrete homomorphism without requiring ramification typeclass search. |
| `DVR.MixedCharacteristic.absoluteRamificationIndex` | The absolute index reuses the ramification index of the canonical localized-integer extension rather than introducing a parallel valuation formula. |

Predicate, comparison map, extension property, and numerical invariant form distinct API layers.
The chapter facade introduces no local prime ideal, localization map, algebra structure, or index;
all of that data has a single owner in `DVR.MixedCharacteristic`.
