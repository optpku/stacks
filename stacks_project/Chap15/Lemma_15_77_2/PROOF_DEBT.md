# API Rationale: Lemma 15.77.2

| Recalled API | Design reason |
|---|---|
| `exists_localizationAway_split_of_residueField_homology_surjective` | Main principal-local splitting theorem from the residue-field homology surjectivity hypothesis. |
| `ModuleCat.derivedExtensionHomologyComparison` | Canonical comparison map whose surjectivity is tested, avoiding a chapter-defined base-change map. |

The split object and principal element remain existential; only the canonical comparison map is
owner data.
