# API Rationale: Lemma 15.128.3

| Recalled API | Design reason |
|---|---|
| `Module.ClosedFiber.existsSectionWithPrescribedVisibleClasses` | At finitely many pairwise distinct closed points, one global section realizes prescribed visible fiber classes. |

The finite family, distinctness proof, and prescribed values are explicit inputs; the resulting
section is existential.  The owner hides CRT representatives in full fibers and exposes only the
visible quotient equalities needed downstream.
