# API Rationale: Lemma 15.3.3

| Recalled API | Design reason |
|---|---|
| `Module.StablyFree.exists_lift_of_le_jacobson` | A quotient map modulo an ideal in the Jacobson radical lifts through a stably free module, with the lift kept existential. |

The Jacobson containment is an explicit mathematical premise; the lifting map is noncanonical and
is not installed as persistent data.
