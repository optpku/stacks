# API Rationale: Lemma 15.78.1

| Recalled API | Design reason |
|---|---|
| `exists_away_termwiseFree_representative_of_primeResidueFieldDerivedHomology_of_isPseudoCoherent_of_isGE` | Produces a principal-local finite-free representative with ranks prescribed by prime residue-field homology. |
| `exists_away_isPerfect_of_primeResidueFieldDerivedHomology_vanishing_below` | Perfectness consequence when the residue-field homology vanishes below the required bound. |
| `DerivedCategory.PrimeResidueField.homology` | Canonical fiber invariant used to state both conclusions. |
| `DerivedCategory.PrimeResidueField.AwayBoundedFiniteFree` | Bundled type for the resulting localized finite-free model. |

The owner separates the invariant, model data, and perfectness consequence; the chapter selects no
principal localization or representative.
