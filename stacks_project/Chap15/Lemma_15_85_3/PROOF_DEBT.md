# API Rationale: Lemma 15.85.3

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.IsTwoTermRepresentative.exists_free` | Existential free degree-zero representative under only the two-term support bounds. |
| `CategoryTheory.IsTwoTermRepresentative.exists_finiteFree` | Noetherian finite-cohomology refinement exposing all required finiteness properties. |
| `CategoryTheory.IsTwoTermRepresentative` | Prop-valued relation between a concrete complex and the represented derived object. |

The representative is always an explicit witness returned by an existential theorem; the library
does not choose one globally from support or finiteness propositions.
