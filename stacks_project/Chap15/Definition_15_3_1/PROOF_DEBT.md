# API Rationale: Definition 15.3.1

| Recalled API | Design reason |
|---|---|
| `Module.StablyIsomorphic` | Stable isomorphism is a property asserting isomorphism after adjoining finite free summands, without choosing those summands globally. |
| `Module.StablyFree` | Stable freeness specializes stable isomorphism to a free target and provides the canonical module-level predicate. |

Both notions remain proposition-valued because complements, ranks, and equivalences are
noncanonical witnesses.
