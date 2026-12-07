# Lemma 15.51.3 integration

The three generic clauses are recalled separately and introduce no chapter proof debt.

| Recalled API | Design reason |
|---|---|
| `FieldAlgebraProperty.QuasiFiniteAt.formalFiber` | Pointwise transfer keeps all prime comparison data explicit. |
| `FieldAlgebraProperty.QuasiFiniteAt.formalFibers` | Packages transfer of every formal fiber at one target prime. |
| `IsPRing.of_quasiFinite` | Ring-level permanence takes the source P-ring proof as the sole Noetherian input and avoids a hidden-base instance. |

