# Lemma 15.51.11 integration

The chapter directly recalls the canonical law instance and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `FieldAlgebraProperty.serreConditionS.formalFiberLaws` | The index `n` remains explicit in both the property and law instance, allowing typeclass search to recover exactly the selected Serre S condition without conflating different indices. |

The five `#synth` checks are intentional interface tests: they verify that the bundled
`FormalFiberLaws` instance exports `EssFiniteTypeBaseChange`, `IsLocal`, `RegularFiberAscent`,
`FaithfullyFlatDescent`, and `SeparableExtension` independently.
