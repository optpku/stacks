# Module projective amplitude and Ext criteria

This layer specializes the abstract derived-category owner to `ModuleCat R` and owns the Ext
recognition criteria used in Chapter 15.  The specialization is kept thin so no module-specific
definition can diverge from the abstract invariant.

## API design

| API | Reuse | Design reason |
| --- | --- | --- |
| `CategoryTheory.HasProjectiveAmplitudeIn` | 5/5 | A compatibility abbreviation for the historical module-category spelling; the abstract owner remains definitional. |
| `CategoryTheory.HasFiniteProjectiveDimension` | 5/5 | The corresponding module-category view of abstract finite projective dimension. |
| `CategoryTheory.hasProjectiveAmplitudeIn_iff_exists_representative` | 5/5 | Preserves the raw module-complex statement used by existing calculations. |
| `CategoryTheory.hasProjectiveAmplitudeIn_iff_exists_bundled` | 5/5 | Gives new consumers the `ProjectiveIn` bundle and its canonical support/projectivity instances. |
| `CategoryTheory.hasFiniteProjectiveDimension_iff` | 5/5 | Exposes the source definition as existence of an integer interval. |
| `ProjectiveAmplitude.existsUnique_truncationBiprod_of_ext_preservesMonomorphisms` | 4/5 | Packages the precise truncation splitting controlled by mono-preservation of one Ext functor; uniqueness is retained because later naturality arguments need it. |
| `ProjectiveAmplitude.existsUnique_truncationGapBiprod_of_ext_isZero` | 4/5 | Specializes the preceding mechanism to a zero Ext functor and removes the degree-`a` summand, matching the gap-truncation application. |
| `CategoryTheory.projectiveAmplitudeIn_ext_vanishing_tfae` | 5/5 | Keeps the four textbook formulations in one `List.TFAE`, allowing consumers to select any implication without four independently drifting iff theorems.  Ext vanishing stays pointwise in the module and class, exactly matching source notation. |

Only `[Ring R]` is required: Noetherian, finite-generation, or boundedness assumptions are not
part of the invariant.  The representative and Ext-vanishing witnesses are explicit propositions,
not ambient instances.

## Proof-unit manifest

All proof units below have exact `:= sorry` bodies and proposition-valued conclusions:

- `CategoryTheory.hasProjectiveAmplitudeIn_iff_exists_representative`
- `CategoryTheory.hasProjectiveAmplitudeIn_iff_exists_bundled`
- `CategoryTheory.hasFiniteProjectiveDimension_iff`
- `CategoryTheory.DerivedCategory.ProjectiveAmplitude.existsUnique_truncationBiprod_of_ext_preservesMonomorphisms`
- `CategoryTheory.DerivedCategory.ProjectiveAmplitude.existsUnique_truncationGapBiprod_of_ext_isZero`
- `CategoryTheory.projectiveAmplitudeIn_ext_vanishing_tfae`

The two module abbreviations are explicit views and introduce no proof or data debt.  Existential
isomorphisms in the conclusions remain under `Prop`; no reusable representative is selected.
