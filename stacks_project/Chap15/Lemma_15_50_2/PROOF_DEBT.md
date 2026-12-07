# Lemma 15.50.2 integration

The chapter directly recalls the formal-fiber owner and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `IsGRing.iff_forall_primePair` | This is the exact `q ≤ p` formulation of tag `07PN`, with no chapter-specific wrapper. |
| `IsGRing.iff_isPRing` | The lower-level equivalence exposes why generic P-ring permanence theorems apply to G-rings. |
| `IsGRing.iff_holdsOnFormalFibers` | The local-ring specialization removes prime-pair bookkeeping for local consumers. |
| `FieldAlgebraProperty.geometricallyRegular` | Geometric regularity is reused as the canonical field-algebra property rather than redefined for this chapter. |
| `FieldAlgebraProperty.geometricallyRegular.formalFiberLaws` | The law package supplies the stability axioms inferred by the generic formal-fiber framework. |

