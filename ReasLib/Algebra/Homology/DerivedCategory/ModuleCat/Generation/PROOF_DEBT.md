# Proof Debt: Generation of the derived category of modules

This leaf owns tag `09PB`. It separates the source-level filtered model from the categorical
resolution, induction principle, and weak-generator consequences.

## API design reasons

| Owner API | Kind | Design reason |
|---|---|---|
| `CategoryTheory.ModuleCat.ringSingle` | explicit abbreviation | Uses the canonical degree-zero embedding of the regular module. It is an abbreviation, not a second derived-category object owner. |
| `CategoryTheory.ModuleCat.negSucc_le_neg` | arithmetic proof | Names the exact comparison needed by the negative filtration tower, avoiding repeated integer-order transport in clients. |
| `CategoryTheory.ModuleCat.exists_splitFilteredModel` | existential proposition | Retains the filtered complex, quasi-isomorphism, split successor maps, exhaustivity, and graded-piece decomposition asserted by the source. The API does not select a model globally. |
| `CategoryTheory.ModuleCat.ringSingleResolution_nonempty` | categorical bridge | Converts the filtered construction to the established `GeneratingFamilyResolution` interface rather than exposing another tower structure. |
| `CategoryTheory.ModuleCat.allDerivedObjects_of_coproducts_triangles_ringShifts` | induction principle | Takes the three two-out-of-three implications explicitly. They are theorem-specific evidence, and requiring a stronger bundled triangulated object property would reject valid callers. |
| `CategoryTheory.ModuleCat.ringSingle_isWeakGenerator` | canonical consequence | States the reusable object-level conclusion in the standard `IsWeakGenerator` vocabulary. |

`HasDerivedCategory.standard` is a local definitional pin because every occurrence of the module
derived category in this construction must use the same standard presentation. It is not exported
as a competing instance. Coproduct availability remains ambient typeclass structure; the chosen
property `T`, triangle implications, and shifted-generator hypotheses remain explicit.

## Proof-unit manifest

The following declarations in
`ReasLib/Algebra/Homology/DerivedCategory/ModuleCat/Generation.lean` have body exactly `:= sorry`:

- `CategoryTheory.ModuleCat.negSucc_le_neg`;
- `CategoryTheory.ModuleCat.exists_splitFilteredModel`;
- `CategoryTheory.ModuleCat.ringSingleResolution_nonempty`;
- `CategoryTheory.ModuleCat.allDerivedObjects_of_coproducts_triangles_ringShifts`;
- `CategoryTheory.ModuleCat.ringSingle_isWeakGenerator`.

`ringSingle` is explicit abbreviation data and must not acquire `sorryAx`. All filtered-model and
resolution witnesses remain under `Prop`.
