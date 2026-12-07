# Definition 15.30.1 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `RingTheory.Sequence.IsKoszulRegularOn` | Keeps module-valued Koszul regularity as positive Koszul-homology vanishing for the canonical finite family. |
| `RingTheory.Sequence.IsH1RegularOn` | Separates the degree-one condition because later implications require less than full Koszul regularity. |
| `RingTheory.Sequence.IsKoszulRegularSequence` | Specializes the module predicate to the regular module instead of duplicating its definition. |
| `RingTheory.Sequence.IsH1RegularSequence` | Gives the parallel ring-valued degree-one predicate. |
| `KoszulComplex.Homology.H1.Comparison.comparison` | Fixes the explicit comparison morphism between the low-degree model and full Koszul homology. |
| `KoszulComplex.Homology.H1.Comparison.comparison_isIso` | Records invertibility separately from the comparison datum. |
| `KoszulComplex.Homology.H1.isH1RegularOn_iff_isZero` | Connects the neutral regularity predicate to the computational low-degree model. |

The chapter introduces no alternate predicate, comparison map, instance, or
notation; all reusable declarations remain in the first-homology owner.
