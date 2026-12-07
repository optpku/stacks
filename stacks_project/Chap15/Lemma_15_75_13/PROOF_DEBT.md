# API Rationale: Lemma 15.75.13

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.IsPerfect.of_faithfullyFlat` | Faithfully-flat descent direction for perfectness, stated for an explicit ring homomorphism. |
| `DerivedCategory.IsPerfect.extension_iff_of_faithfullyFlat` | The iff view lets consumers move perfectness across extension of scalars without repeating the descent argument. |

The two views deliberately remain separate: one is a one-way descent theorem and the other is the
equivalence used by base-change consumers.
