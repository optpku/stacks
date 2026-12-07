# API Rationale: Lemma 15.126.9

| Recalled API | Design reason |
|---|---|
| `IsLocalRing.IsSystemOfParameters.exists_cons_stable` | A head can be chosen so all sufficiently controlled perturbations preserve the parameter sequence and its quotient length. |
| `IsLocalRing.IsSystemOfParameters.StableUnderHeadPerturbation` | The shared stability predicate bundles the admissible-perturbation quantifier. |
| `StableUnderHeadPerturbation.isSystemOfParameters` | Parameter preservation is exposed as one independent consequence. |
| `StableUnderHeadPerturbation.length_eq` | Quotient-length invariance is exposed as the numerical companion. |

The head parameter is existential; the stability property is reusable and proof-independent.
Separating its two consequences keeps consumers from carrying irrelevant length or parameter facts.
