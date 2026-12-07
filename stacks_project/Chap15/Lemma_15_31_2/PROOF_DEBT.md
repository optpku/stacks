# Lemma 15.31.2 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `AffineBlowupChart.Presentation.Tuple.map_bijective_of_isH1RegularSequence` | States the source theorem on the fixed tuple presentation map using exactly `H1` regularity. |
| `AffineBlowupChart.Presentation.Tuple.Quotient` | Exposes the polynomial quotient by the displayed chart relations as canonical data. |
| `AffineBlowupChart.Presentation.Tuple.map` | Exposes the explicit quotient lift to the affine blowup chart before bijectivity is proved. |

The chapter does not manufacture an inverse from bijectivity or duplicate the
relation ideal and quotient construction.
