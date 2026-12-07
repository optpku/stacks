# API Rationale: Lemma 15.75.3

| Recalled API | Design reason |
|---|---|
| `ModuleCat.isPerfect_iff_exists_finiteProjectiveResolution` | Owns the module-level equivalence between perfectness and a finite finite-projective resolution. |
| `ModuleCat.FiniteProjective.HasResolutionLE` | Names the bounded resolution witness separately, so downstream constructions can reuse its length and maps. |

The source statement is represented by checks only; resolution data remains explicit in the owner and
is not chosen by a chapter-local placeholder.
