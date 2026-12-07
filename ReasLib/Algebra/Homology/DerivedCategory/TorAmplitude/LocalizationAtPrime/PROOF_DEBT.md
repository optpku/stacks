# Proof Debt: Prime-Local Tor-Amplitude Criterion

| API | Design reason |
|---|---|
| `DerivedCategory.localizedAtPrime` | Names the canonical derived extension to `Localization.AtPrime p`; it is an abbreviation and introduces no localization map. |
| `HasTorAmplitudeIn.localizationAtPrime_tfae` | Packages global, all-prime, and all-maximal-prime tests in one criterion so callers can select the available local data. |

The localization abbreviation is explicit. The sole theorem in
`ReasLib/Algebra/Homology/DerivedCategory/TorAmplitude/LocalizationAtPrime.lean`
has body exactly `:= sorry`; its proof reflects homology vanishing from maximal localizations.
`#print axioms localizedAtPrime` reports inherited debt from the canonical derived
scalar-extension datum; this leaf does not select or construct a second localized object.
