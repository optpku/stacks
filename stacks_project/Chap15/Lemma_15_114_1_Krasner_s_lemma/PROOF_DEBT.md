# API Rationale: Lemma 15.114.1

| Recalled API | Design reason |
|---|---|
| `IsCompleteLocalRing.existsRoot_of_smallPerturbation` | Krasner's lemma is expressed as persistence of a simple root under sufficiently small coefficient perturbation, a formulation reusable without fixing a polynomial presentation in the chapter. |

The owner theorem uses the complete-local-ring namespace and states only the existence of the
perturbed root.  It does not select a root as data or introduce a chapter-specific topology.
