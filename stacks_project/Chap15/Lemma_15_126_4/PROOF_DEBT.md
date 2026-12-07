# API Rationale: Lemma 15.126.4

| Recalled API | Design reason |
|---|---|
| `IsLocalRing.IsSystemOfParameters.exists_cons_singleton_stable` | A head parameter can be chosen so singleton perturbations preserve both parameter status and quotient length. |
| `IsLocalRing.IsSystemOfParameters.StableUnderHeadPerturbation` | Stability is bundled as a proposition on a parameter sequence and perturbation ideal, shared by existence and consequence theorems. |
| `StableUnderHeadPerturbation.isSystemOfParameters` | The bundle's first projection states that every allowed perturbed sequence remains a system of parameters. |
| `StableUnderHeadPerturbation.length_eq` | The second projection records invariance of the relevant quotient length. |

The selected head is existential, while stability is a reusable property.  Parameter preservation
and length preservation are exposed separately because downstream arguments may need only one.
