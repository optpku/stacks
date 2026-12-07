# Lemma 15.38.1 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingHom.MaximalIdealAdic.formallySmooth_iff_hasSquareZeroLifts` | Recalls the full admissible square-zero lifting characterization. |
| `RingHom.MaximalIdealAdic.formallySmooth_iff_hasSmallExtensionLifts` | Recalls the smaller Noetherian test family without duplicating its predicates in the chapter. |

The reusable owner keeps the lifting predicates universe-polymorphic and
separates the unconditional restriction to small extensions from the
Noetherian converse.
