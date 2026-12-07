# Lemma 15.67.15 integration

The canonical `DerivedCategory.localizedAtPrime` abbreviation supplies scalar extension; this
`0B67` facade introduces neither a localization map nor proof debt.

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.HasTorAmplitudeIn.localizationAtPrime_tfae` | One `List.TFAE` packages global, all-prime, and all-maximal-prime tests so callers can select the local criterion they possess without proliferating one-way lemmas. |
