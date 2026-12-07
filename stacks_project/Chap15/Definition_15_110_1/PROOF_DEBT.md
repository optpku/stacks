# API Rationale: Definition 15.110.1

| Recalled API | Design reason |
|---|---|
| `IsFormallyCatenaryRing` | The class packages equidimensionality of every minimal-prime quotient of the maximal-ideal completion as a canonical local-ring property. |
| `IsFormallyCatenaryRing.equidimensional_completion_quotient` | The projection gives the exact quotient-space conclusion for a supplied minimal prime. |
| `IsFormallyCatenaryRing.iff` | The characterization exposes the defining condition as a rewrite theorem without tying consumers to class internals. |

Formal catenarity is a proposition-valued class; completions and prime quotients remain canonical
constructions.  The projection and equivalence support direct use and rewriting while avoiding a
selected equidimensional decomposition.
