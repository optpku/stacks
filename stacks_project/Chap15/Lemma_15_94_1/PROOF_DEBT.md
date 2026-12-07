# API Rationale: Lemma 15.94.1

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.End.Power.augmentationSystem` | The powers of an endomorphism form a canonical augmented inverse system, reusable beyond derived categories. |
| `CategoryTheory.DerivedCategory.PrincipalPower.existsShiftInverse` | Eventual inversion of the shift is existential because the inverse morphism depends on a stable cutoff and is not canonical data. |
| `CategoryTheory.DerivedCategory.PrincipalPower.augmentation_isIso` | The theorem records invertibility of the canonical augmentation rather than selecting an opaque replacement isomorphism. |
| `CategoryTheory.DerivedCategory.PrincipalPower.existsStableCutoff_of_isNoetherian` | Noetherianity supplies a cutoff propositionally; the cutoff remains a witness, not a global choice or instance. |
| `CategoryTheory.DerivedCategory.PrincipalPower.cokernelSystem_isIsomorphic` | The system-level isomorphism packages eventual stabilization in the categorical form needed by limits. |
| `Module.IsPowerTorsionStableAt` | The module predicate isolates the algebraic stabilization condition at an explicit stage and can be checked independently of derived machinery. |

The API descends from generic endomorphism systems to principal-power derived systems and finally
to module stabilization. Cutoffs and inverse witnesses remain existential, while the canonical
augmentation and systems are concrete data.
