# API Rationale: Lemma 15.77.3

| Recalled API | Design reason |
|---|---|
| `exists_localizationAway_threeTermSplit_of_residueField_homology_surjective` | Adjacent-degree refinement producing the localized finite-free middle term and three-term split. |
| `exists_localizationAway_split_of_residueField_homology_surjective` | One-degree splitting primitive reused by the refinement. |
| `ModuleCat.derivedExtensionHomologyComparison` | Canonical homology comparison map shared by both surjectivity hypotheses. |

The refinement depends on, but does not duplicate, the one-step split owner.  This source file is a
recall only and selects no localization or decomposition.
