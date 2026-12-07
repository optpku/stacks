# API Rationale: Theorem 15.116.18

| Recalled API | Design reason |
|---|---|
| `IsWeakSolutionFor.exists_of_epp` | Epp's theorem is exposed as existence of the canonical weak-solution predicate for the given DVR extension. |
| `IsWeakSolutionFor` | Recalling the target predicate makes the facade's conclusion explicitly compatible with all preceding branch, tower, and base-change APIs. |

The theorem is existential because ramification-eliminating extensions are noncanonical.  The
owner returns the reusable solution property rather than a chapter-specific witness bundle or a
globally installed extension.
