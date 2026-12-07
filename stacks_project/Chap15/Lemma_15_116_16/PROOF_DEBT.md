# API Rationale: Lemma 15.116.16

| Recalled API | Design reason |
|---|---|
| `KummerArtinSchreier.FiniteLevel.Descent.exists_totallyRamified` | Descent from an adequate finite level produces the totally ramified extension required by the elimination step. |
| `KummerArtinSchreier.FiniteLevel.Descent.exists_totallyRamified_of_extension` | The extension-model companion preserves existing DVR tower data and avoids field/ring reconstruction. |
| `PerfectClosure.powerIntersection` | The canonical intersection records elements lying in every relevant power image across the perfect closure. |
| `PerfectClosure.mem_powerIntersection_iff` | The membership equivalence is the elementwise rule used to choose a sufficiently deep finite level. |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.OnBaseChange` | The at-level base-change predicate packages the precise boundedness condition for descent. |
| `KummerArtinSchreier.FiniteLevel.IsAtLevel.OnBaseChange.toAfterBaseChange` | Transport to the post-base-change condition is named so level bookkeeping is performed once in the owner. |

The power intersection supplies canonical ambient data, while level bounds and resulting extensions
remain propositions and existential witnesses.  Separate field and extension views keep algebra
structure transport out of downstream proofs.
