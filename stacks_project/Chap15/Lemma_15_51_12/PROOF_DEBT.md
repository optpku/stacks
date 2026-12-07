# Lemma 15.51.12 integration

The chapter directly recalls the canonical law instance and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `FieldAlgebraProperty.cohenMacaulay.formalFiberLaws` | Although Cohen-Macaulayness depends only on the algebra ring, the common field-algebra signature lets every generic P-ring theorem consume the same permanence-law interface. |

The five `#synth` checks confirm that the bundled law instance participates in typeclass search
through each independent parent law, rather than only through the aggregate class.
