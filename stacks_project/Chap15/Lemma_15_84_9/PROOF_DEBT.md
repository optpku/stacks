# API Rationale: Lemma 15.84.9

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.localized_hasTorAmplitudeIn_over_base_of_pseudoCoherent_of_baseResidueFieldHomology_vanishing` | Localized Tor-amplitude criterion with presentation and residue-field vanishing evidence explicit. |
| `CategoryTheory.ModuleCat.derivedExtensionOfScalars` | Canonical derived localization/base-change functor used for the first object transport. |
| `CategoryTheory.ModuleCat.derivedRestrictionOfScalars` | Canonical restriction functor used to view the localized object over the localized and original bases. |
| `CategoryTheory.DerivedCategory.PrimeResidueField.homology` | Canonical residue-field fiber homology object appearing in the vanishing hypothesis. |

The recognition theorem refers to named functors and the canonical fiber object, so it does not
hide local algebra instances or select alternative localization models.
