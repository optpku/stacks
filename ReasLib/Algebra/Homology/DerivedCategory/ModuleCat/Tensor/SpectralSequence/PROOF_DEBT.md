# Proof Debt: Derived tensor spectral sequences

This leaf owns the two bounded-above derived tensor spectral-sequence interfaces for tag `0662`.
It records page and abutment formulas without choosing a public spectral sequence or filtered
complex.

## API design reasons

| Owner API | Design reason |
|---|---|
| `abutment` | Names the common derived-tensor cohomology target once, so both orientations visibly converge to the same object. It is a transparent abbreviation over canonical homology and derived tensor owners. |
| `rightPageTwo`, `leftPageTwo` | Keep the two filtration orientations separate. Each is a transparent abbreviation, so no second page object is selected or stored. |
| `ConvergesTo` | Packages filtered-complex convergence and the abutment identifications as an existential proposition. The witness is deliberately not installed as global data. |
| `ConvergesTo.spec` | Gives downstream proofs a stable unfolding theorem while leaving the representation of the convergence predicate free to change. |
| `IsRightCohomology`, `IsLeftCohomology` | Separate the two page-two formulas while sharing `ConvergesTo`; an orientation is requested explicitly rather than inferred by typeclass search. |
| `IsRightCohomology.spec`, `IsLeftCohomology.spec` | Expose the exact conjunction owned by each predicate without encouraging callers to unfold definitions. |
| `IsRightCohomology.pageTwo`, `IsLeftCohomology.pageTwo` | Provide the page-identification projection at explicit bidegrees. The isomorphism remains under `Nonempty`, so the API does not choose coherence-sensitive data. |
| `IsRightCohomology.converges`, `IsLeftCohomology.converges` | Project the shared convergence fact without reconstructing or selecting a filtered complex. |
| `existsRightCohomology`, `existsLeftCohomology` | State the two source clauses independently. Their existential targets are propositions, preserving the concrete-data boundary. |
| `existsPair` | Supplies the common downstream use case without asserting that the two orientations are definitionally the same spectral sequence. |
| `pageTwoDifferential` | Exposes the source bidegree convention as a transparent abbreviation of the canonical page differential; it contains no proof-selected morphism. |

`K` and `L` are explicit because page orientation and the abutment depend on their order. The ring
structure remains ambient. The `DerivedCategory.Minus` boundary is intentional: bounded-above
objects are the source hypothesis of tag `0662`, rather than a hidden boundedness witness.

## Proof-unit manifest

The following declarations in
`ReasLib/Algebra/Homology/DerivedCategory/ModuleCat/Tensor/SpectralSequence.lean` have body exactly
`:= sorry`:

- `CategoryTheory.DerivedCategory.TensorSpectralSequence.ConvergesTo.spec`;
- `CategoryTheory.DerivedCategory.TensorSpectralSequence.IsRightCohomology.spec`;
- `CategoryTheory.DerivedCategory.TensorSpectralSequence.IsRightCohomology.pageTwo`;
- `CategoryTheory.DerivedCategory.TensorSpectralSequence.IsRightCohomology.converges`;
- `CategoryTheory.DerivedCategory.TensorSpectralSequence.IsLeftCohomology.spec`;
- `CategoryTheory.DerivedCategory.TensorSpectralSequence.IsLeftCohomology.pageTwo`;
- `CategoryTheory.DerivedCategory.TensorSpectralSequence.IsLeftCohomology.converges`;
- `CategoryTheory.DerivedCategory.TensorSpectralSequence.existsRightCohomology`;
- `CategoryTheory.DerivedCategory.TensorSpectralSequence.existsLeftCohomology`;
- `CategoryTheory.DerivedCategory.TensorSpectralSequence.existsPair`.

Every listed target is a proposition. The four page/abutment/differential abbreviations are
explicit data over existing owners and contain no `sorry`. Their axiom audit may inherit
`sorryAx` from lower-level proposition-valued derived-tensor availability; this leaf introduces no
new non-proposition witness. The explicit page differential itself has no `sorryAx`.
