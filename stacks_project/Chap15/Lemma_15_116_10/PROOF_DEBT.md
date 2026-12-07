# API Rationale: Lemma 15.116.10

| Recalled API | Design reason |
|---|---|
| `IsLocalRing.ResidueField.Section.exists_of_isNilpotent_maximalIdeal` | A nilpotent maximal ideal guarantees existence of a residue-field section, stated existentially because the section is generally noncanonical. |
| `IsLocalRing.ResidueField.Section.exists_compatible` | Compatible sections can be chosen across the relevant local map, with the choice kept inside an existence theorem. |
| `IsLocalRing.ResidueField.Section` | A section is bundled homomorphism data together with its right-inverse law, ensuring the map and proof stay coherent. |
| `IsLocalRing.ResidueField.Section.spec` | The specification theorem exposes the residue quotient identity without unfolding the bundle. |
| `IsLocalRing.ResidueField.Section.nonempty_iff_exists_hom` | Nonemptiness is characterized by an ordinary homomorphism criterion, separating existence from selection. |
| `IsLocalRing.ResidueField.Section.Compatible` | Compatibility of two sections is a proposition on existing data, not an additional structure or global instance. |
| `IsLocalRing.ResidueField.Section.compatible_iff` | The elementwise equivalence provides a practical computation rule for the abstract compatibility predicate. |
| `IsLocalRing.ResidueField.Section.exists_compatible_of_isNilpotent_maximalIdeal` | The combined nilpotence theorem supplies compatible sections in one step without forcing callers to sequence noncanonical choices. |

Sections are explicit data only after a caller chooses them; existence and compatibility remain
proposition-valued.  The bundle, its specification, and practical existence criteria are separated
to keep noncanonical residue lifts out of global typeclass state.
