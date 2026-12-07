# Definition 15.23.9 API rationale

This entry is a pure recall and introduces no proof unit or new alias.

| Recalled API | Design reason |
| --- | --- |
| `Module.Dual R (Module.Dual R M)` | The reflexive hull is literally the canonical double-dual type; a second public name would add no abstraction. |
| `Module.Dual.eval` | Later comparison theorems use the canonical evaluation map into that hull. |

The type exists over a commutative semiring and additive commutative monoid, so
the definition does not inherit the finite Noetherian domain assumptions of the
later theorems.
