# Proof Debt: Stagewise filtered-complex convergence criteria

This leaf owns the stage-cohomology criteria used by tag `0H7W`, in a form reusable for any
abelian category.

## API design reasons

| Owner API | Design reason |
|---|---|
| `eventuallyVanishesAbove` | Names degreewise eventual zero cohomology of high filtration stages. The cutoff remains existential in `Prop` because no canonical integer is available. |
| `eventuallyStabilizesBelow` | Names degreewise eventual invertibility of low-stage cohomology maps, again without choosing a cutoff or inverse. |
| `eventuallyVanishesAbove_of_acyclic` | Converts the stronger source hypothesis of eventual stage acyclicity to the reusable cohomology condition. |
| `eventuallyStabilizesBelow_of_quasiIso` | Converts eventual quasi-isomorphism of stage inclusions to the exact cohomology stabilization predicate. |
| `associated_isBounded` | Separates boundedness of the associated spectral sequence from filtration conclusions so consumers can request only this result. |
| `Cohomology.isFinite` | States finiteness of induced cohomology filtrations intrinsically, without selecting filtration bounds. |
| `associated_abuts` | Exposes abutment separately from regularity/completeness when later arguments need only the graded target. |
| `associated_converges` | Packages the full convergence conclusion from association and the two stagewise criteria. |

The filtered complex `K`, spectral sequence `E`, and association proof are explicit theorem
inputs. Vanishing, stabilization, acyclicity, and quasi-isomorphism evidence are ordinary
propositions rather than instances because they are proof-specific. The assumptions stop at an
abelian category; no module, finiteness, or boundedness class is added.

## Proof-unit manifest

The following declarations in
`ReasLib/CategoryTheory/Filtration/Complex/ConvergenceCriteria.lean` have body exactly
`:= sorry`:

- `CategoryTheory.FilteredComplex.StageCohomology.eventuallyVanishesAbove_of_acyclic`;
- `CategoryTheory.FilteredComplex.StageCohomology.eventuallyStabilizesBelow_of_quasiIso`;
- `CategoryTheory.FilteredComplex.StageCohomology.associated_isBounded`;
- `CategoryTheory.FilteredComplex.StageCohomology.Cohomology.isFinite`;
- `CategoryTheory.FilteredComplex.StageCohomology.associated_abuts`;
- `CategoryTheory.FilteredComplex.StageCohomology.associated_converges`.

All targets are propositions. The two criterion definitions are explicit logical predicates and
contain no proof-selected data.
