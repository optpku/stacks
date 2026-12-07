# API Rationale: Lemma 15.129.5

| Recalled API | Design reason |
|---|---|
| `Module.Projective.existsFiniteStablyFreeSummandContaining` | A finite subset is contained in a finite stably free direct summand, the correct approximation when a genuinely free summand cannot yet be produced. |

Stable freeness records existence of an auxiliary free complement rather than choosing one
globally.  The result keeps the ambient projective module unrestricted in size.
