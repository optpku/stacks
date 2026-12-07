# API Rationale: Lemma 15.87.14

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.SequentialInverseSystem.IsMittagLeffler.iff_r1Vanishing_of_countableCoproduct` | Emmanouil criterion packaged as the exact bidirectional recognition theorem. |
| `CategoryTheory.SequentialInverseSystem.countableCoproduct` | Explicit stagewise countable-coproduct system used in the second vanishing test. |
| `CategoryTheory.SequentialInverseSystem.Milnor.ProductCone.canonicalR1` | Canonical Milnor cokernel object representing the first derived limit. |

The auxiliary system and `R1` object are concrete owners; the Mittag-Leffler equivalence is a
separate proposition and selects neither datum from its vanishing proofs.
