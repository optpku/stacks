# API Rationale: Lemma 15.86.5

| Recalled API | Design reason |
|---|---|
| `Algebra.H1Cotangent.baseChangeComparison_ker_finiteProjective` | Finite-projectivity theorem for the kernel of the canonical `H1` pushout comparison under the two LCI hypotheses. |
| `Algebra.H1Cotangent.baseChangeComparison` | Shared explicit comparison map whose kernel is being studied. |

The kernel property is attached to the existing map owner; the chapter does not define a second
kernel object or install its finite/projective evidence through local instances.
