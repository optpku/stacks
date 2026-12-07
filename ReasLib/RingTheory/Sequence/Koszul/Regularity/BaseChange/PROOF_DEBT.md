# Koszul regularity under base change: API design and proof debt

This leaf separates the general flat `IsBaseChange` transport from the
canonical tensor-product specialization used by Stacks tag `062H`, and also
owns the flat-quotient base-change results tagged `0CEP`.

## API design reasons

| Declaration | Design reason |
| --- | --- |
| `RingTheory.Sequence.IsH1RegularOn.of_flat_of_isBaseChange` | Uses the weakest available module transport input: an arbitrary linear map satisfying the canonical `IsBaseChange S g` predicate. |
| `RingTheory.Sequence.IsH1RegularOn.of_flat` | Specializes the owner theorem to `S tensor[R] M`, avoiding repeated construction of the tensor base-change map. |
| `RingTheory.Sequence.IsKoszulRegularOn.of_flat_of_isBaseChange` | Provides the all-positive-homology analogue at the same weakest module interface. |
| `RingTheory.Sequence.IsKoszulRegularOn.of_flat` | Gives the textbook tensor-product specialization. |
| `RingTheory.Sequence.IsQuasiRegularSequence.baseChange_of_flat_quotient` | Retains arbitrary tensor base change `A' tensor[A] B`; flatness is required only for the quotient by the generated ideal. |
| `RingTheory.Sequence.IsH1RegularSequence.baseChange_of_flat_quotient` | Exposes the parallel `H1` statement directly on the finite family. |

Flatness and scalar-tower data remain canonical typeclass inputs. The general
owner takes the base-change map as explicit mathematical data; the tensor
convenience theorem introduces no local instance or alternate scalar action.

## Exact proof-unit manifest

All six declarations in
`ReasLib/RingTheory/Sequence/Koszul/Regularity/BaseChange.lean` have bodies
exactly `:= sorry`:

1. `RingTheory.Sequence.IsH1RegularOn.of_flat_of_isBaseChange`
2. `RingTheory.Sequence.IsH1RegularOn.of_flat`
3. `RingTheory.Sequence.IsKoszulRegularOn.of_flat_of_isBaseChange`
4. `RingTheory.Sequence.IsKoszulRegularOn.of_flat`
5. `RingTheory.Sequence.IsQuasiRegularSequence.baseChange_of_flat_quotient`
6. `RingTheory.Sequence.IsH1RegularSequence.baseChange_of_flat_quotient`

