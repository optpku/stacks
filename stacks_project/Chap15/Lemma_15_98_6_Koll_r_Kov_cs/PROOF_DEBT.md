# API Rationale: Lemma 15.98.6

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.IdealPower.HomologySystem.quotientLimit` | The degreewise Kollár--Kovács comparison identifies the quotient-of-cohomology limit with the homology-of-derived-quotients limit, using only the required preceding Mittag--Leffler hypothesis. |
| `DerivedCategory.IdealPower.HomologySystem.adicLimit` | The adic-limit object is named concrete data so the degreewise comparison has a stable target independent of proof presentation. |

Finiteness and Mittag--Leffler evidence remain explicit families because they vary by degree. The
source uses a typed function check to select the exact degree `i - 1` hypothesis instead of adding
a less general chapter theorem.
