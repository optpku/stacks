# API Rationale: Definition 15.10.1

| Recalled API | Design reason |
|---|---|
| `I <= Ring.jacobson A` | A Zariski pair is represented directly by ideal containment in the canonical Jacobson radical, avoiding a redundant wrapper class. |

The ideal is the only data; the containment is an explicit proposition.
