# Lemma 15.33.1 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Algebra.Generators.ker_isKoszulRegularIdeal_of_presentation` | Gives the one-way transport used when a proof starts from a distinguished presentation. |
| `Algebra.Generators.ker_isKoszulRegularIdeal_iff` | Records the source statement as presentation independence without choosing an equivalence between presentations. |

Both presentation index types require only `Finite` and may live in different
universes. The chapter does not introduce a second kernel or regularity
predicate.
