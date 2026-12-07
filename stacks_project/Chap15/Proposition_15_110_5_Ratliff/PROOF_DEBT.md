# API Rationale: Proposition 15.110.5

| Recalled API | Design reason |
|---|---|
| `typed specialization of UniversallyCatenaryRing.iff_formallyCatenary` | The source check fixes the local-ring and universe parameters of Ratliff's equivalence. |
| `UniversallyCatenaryRing.iff_formallyCatenary` | The canonical owner theorem gives a symmetric rewrite between the two ring classes. |

An equivalence is preferable to two chapter wrappers because it supports rewriting in either
direction and centralizes all Noetherian/local assumptions in the existing classes.  No catenary
chain or completion witness is exposed.
