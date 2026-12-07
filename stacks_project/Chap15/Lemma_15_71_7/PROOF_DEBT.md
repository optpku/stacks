# Lemma 15.71.7 integration

| Recalled API | Design reason |
| --- | --- |
| `Module.IsIdealProjective.dual` | Source predicate consequence for the dual of a finite module. |
| `Module.projectiveFactorIdeal.le_dual` | Strong inclusion transporting every good scalar simultaneously. |
| `Factorisation.FiniteProjective.dualMap` | Structured construction that reverses the two maps and uses finite projectivity of the dual midpoint. |

Finiteness is required on the source module precisely to upgrade a projective factorisation to a
finite-projective one before dualizing.  The facade contains no local construction or proof.
