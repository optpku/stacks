# Lemma 15.31.4 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingTheory.Sequence.IsQuasiRegularSequence.baseChange_of_flat_quotient` | Preserves quasi-regularity under arbitrary tensor base change while requiring flatness only of the quotient by the generated ideal. |
| `RingTheory.Sequence.IsH1RegularSequence.baseChange_of_flat_quotient` | Supplies the parallel first-homology statement directly on the finite family. |

The arbitrary target algebra remains explicit, and the chapter introduces no
temporary tensor-product algebra or module instance.
