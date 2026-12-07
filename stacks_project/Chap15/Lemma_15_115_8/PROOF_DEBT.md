# API Rationale: Lemma 15.115.8

| Recalled API | Design reason |
|---|---|
| `DVR.Field.IsTamelyRamified.normalClosure` | Tameness is preserved by the canonical normal closure, providing the structural bridge to Galois arguments. |
| `DVR.Field.IsTamelyRamified.existsGaloisExtension` | The existential Galois overfield theorem returns only the required finite tame extension rather than selecting a canonical algebraic closure model. |
| `DVR.Field.IsTamelyRamified.existsCommonExtension` | A common finite separable tame overfield lets two tame extensions be compared symmetrically. |

Normal closure, a single Galois envelope, and a common envelope serve different descent arguments.
They are separate APIs and remain existential where the mathematics supplies no canonical overfield.
