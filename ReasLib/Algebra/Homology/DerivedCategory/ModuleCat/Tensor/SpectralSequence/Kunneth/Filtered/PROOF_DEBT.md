# Proof Debt: The filtered Kunneth spectral sequence

This leaf owns the filtered tensor model and first-page spectral-sequence existence statement for
tag `0H7Y`.

## API design reasons

| Owner API | Design reason |
|---|---|
| `Kunneth.Filtered.existsSpectralSequence` | Keeps the filtered tensor model, its derived representation isomorphism, associated spectral sequence, abutment identifications, and page-one identifications in one existential proposition so all witnesses are coherent. The returned implication takes the four source stage-control hypotheses and produces boundedness, finite cohomology filtrations, and convergence together. |

`K` and `L` are explicit because their filtration order determines the convolution page formula.
The four eventual stage conditions are explicit proposition inputs, not typeclasses. The standard
derived-category instance is a local instance-diamond pin only; it does not enter the public
statement as alternate data.

## Proof-unit manifest

`CategoryTheory.Kunneth.Filtered.existsSpectralSequence` in
`ReasLib/Algebra/Homology/DerivedCategory/ModuleCat/Tensor/SpectralSequence/Kunneth/Filtered.lean`
has body exactly `:= sorry`. Its complete target is a proposition, including every filtered
complex, isomorphism, spectral sequence, and cutoff witness.
