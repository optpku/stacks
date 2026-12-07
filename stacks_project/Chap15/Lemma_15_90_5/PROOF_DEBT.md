# API Rationale: Lemma 15.90.5

| Recalled API | Design reason |
|---|---|
| `KoszulComplex.RelationModule.shortExact` | Canonical short exact presentation of a finitely generated ideal by its relation module. |
| `KoszulComplex.RelationModule.span_le_annihilator` | Fine-grained annihilator bound for the kernel/relation module. |

The short complex and relation module are owned with the Koszul presentation; the annihilator fact
is separate so later arguments need not unpack exactness.
