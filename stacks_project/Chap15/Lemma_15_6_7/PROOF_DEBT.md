# API Rationale: Lemma 15.6.7

| Recalled API | Design reason |
|---|---|
| `ModuleCat.Pullback.rightAdjoint_finite` | The pullback right adjoint preserves finite modules under the stated finite-ring hypotheses. |

Finiteness is exposed as a property of the canonical right adjoint, not by constructing a second
finite-module functor.
