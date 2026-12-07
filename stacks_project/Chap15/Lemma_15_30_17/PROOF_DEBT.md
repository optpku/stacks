# Lemma 15.30.17 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingTheory.Sequence.UpperTriangular.Ring` | Uses the explicit polynomial localization in which all universal diagonal entries are inverted. |
| `RingTheory.Sequence.UpperTriangular.family` | Defines the transformed family by the displayed upper-triangular matrix rather than selecting a regular family existentially. |
| `RingTheory.Sequence.UpperTriangular.faithfullyFlat` | Exposes faithful flatness independently for base-change consumers. |
| `RingTheory.Sequence.UpperTriangular.smooth` | Exposes smoothness independently of the regularity conclusion. |
| `RingTheory.Sequence.IsKoszulRegularSequence.isRegular_upperTriangular` | Gives regularity of the explicit transformed family under the necessary proper-span hypothesis. |
| `RingTheory.Sequence.IsKoszulRegularSequence.map_span_eq_span_upperTriangular` | Records equality of the extended original ideal and transformed-family ideal. |

The owner also specifies the universal matrix pointwise. No ring, matrix,
family, or inverse is obtained from an existential theorem, and the chapter
adds no local algebra or localization instances.
