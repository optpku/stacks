# API Rationale: Lemma 15.111.9

| Recalled API | Design reason |
|---|---|
| `typed specialization of Ideal.ResidueField.Invariant.normal` | The source check records normality for the residue extension induced by one lying-over prime pair. |
| `typed specialization of Ideal.ResidueField.Invariant.stabilizerHom_surjective` | The decomposition-group action is shown to surject onto residue-field automorphisms. |
| `Ideal.ResidueField.Invariant.normal` | Normality is the invariant field-extension conclusion and remains atomic. |
| `Ideal.ResidueField.Invariant.stabilizerHom` | The canonical homomorphism from the prime stabilizer to residue-field automorphisms is concrete owner data. |
| `Ideal.ResidueField.Invariant.stabilizerHom_surjective` | Surjectivity attaches to that map without selecting lifts of automorphisms. |
| `FixedPoints.subring_isInvariant` | The fixed-subring extension discharges the generic invariant-extension hypothesis. |

The local `letI` residue-field algebra is scoped to the chosen lying-over pair because competing
pairs can induce different algebra paths and a global instance would create an instance diamond.
The stabilizer map is canonical once the pair is fixed; its surjectivity is a separate property.
