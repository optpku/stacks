# API Rationale: Lemma 15.112.9

| Recalled API | Design reason |
|---|---|
| `DVR.Field.IsUnramified.IsUnramifiedOnTower` | The predicate packages the branchwise intermediate-to-top condition over integral closures. |
| `DVR.Field.IsUnramified.atIntegralClosureTower` | Two local unramified branch conditions compose at a chosen top prime. |
| `DVR.Field.IsUnramified.ofIntegralClosureTower` | The global field-level theorem quantifies over branches and concludes tower composition. |
| `DVR.Field.IsUnramified` | The invariant global predicate is recalled independently of the tower helper. |

Branchwise and global APIs are separate so local prime arguments do not unpack universal field
conditions.  Integral-closure contractions are canonical data; no prime above a branch is selected by
the global theorem.
