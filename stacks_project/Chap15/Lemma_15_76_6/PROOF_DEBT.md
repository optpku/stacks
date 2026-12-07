# API Rationale: Lemma 15.76.6

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.ResidueField.homology` | Canonical residue-field homology object, shared by all three source clauses. |
| `DerivedCategory.ResidueField.finiteDimensional_and_eventually_isZero` | Finiteness and eventual vanishing criterion for the residue-field homology. |
| `DerivedCategory.ResidueField.existsBoundedAboveFreeModel` | Existence of a bounded-above minimal free model. |
| `DerivedCategory.ResidueField.boundedAboveFreeModel_unique` | Uniqueness view for comparing two such models. |

The homology object is explicit owner data, while existence and uniqueness remain propositions.  No
minimal model is selected by a source-level `sorry`.
