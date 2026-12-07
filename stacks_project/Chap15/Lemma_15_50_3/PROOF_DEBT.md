# Lemma 15.50.3 integration

The three clauses are recalled separately because downstream proofs use them at different
granularities; the chapter has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `IsGRing.QuasiFiniteAt.formalFiber` | Owns the pointwise prime-comparison transfer in clause (1). |
| `IsGRing.QuasiFiniteAt.formalFibers` | Owns the all-formal-fibers transfer at one target prime in clause (2). |
| `IsGRing.of_quasiFinite` | Owns the ring-level permanence result in clause (3), with the source G-ring proof explicit because its base cannot be inferred from the target. |

