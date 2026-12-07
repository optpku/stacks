# API Rationale: Lemma 15.76.7

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.PrimeResidueField.homology` | Prime-local residue-field homology object used as the invariant. |
| `DerivedCategory.PrimeResidueField.finiteDimensional_and_finiteSupport` | Joint finite-dimensionality and finite-support conclusion in the source form. |
| `DerivedCategory.PrimeResidueField.existsAwayFreeModel` | Produces the minimal free model after passing to a suitable principal localization. |

The owner keeps the prime and away-localization witness explicit; the chapter only recalls the
three-layer API.
