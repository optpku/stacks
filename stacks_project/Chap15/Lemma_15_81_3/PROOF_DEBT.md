# API Rationale: Lemma 15.81.3

| Recalled API | Design reason |
|---|---|
| `Module.finitePresentationRelativeTo_iff_of_finite` | Preservation and reflection of relative finite presentation across a finite scalar extension. |

The iff owner keeps the finite extension hypothesis at the map/algebra boundary and avoids two
duplicated one-way wrappers.
