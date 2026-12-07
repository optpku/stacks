# API Rationale: Lemma 15.92.22

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.DerivedCompletion.existsFilteredSpectralSequence` | Existence is proved propositionally before choosing any spectral-sequence data for a filtered complex. |
| `DerivedCategory.DerivedCompletion.FilteredSpectralSequence` | The structure bundles a selected spectral sequence with its source, target, and completeness laws so the pages remain coherent. |
| `DerivedCategory.DerivedCompletion.FilteredSpectralSequence.pageOneIso` | The first-page identification is explicit isomorphism data used for calculations. |
| `DerivedCategory.DerivedCompletion.FilteredSpectralSequence.targetIso` | The abutment comparison identifies the target with completion of the filtered complex. |
| `DerivedCategory.DerivedCompletion.FilteredSpectralSequence.pageIsDerivedComplete` | Pagewise completeness is a separate property that supports later convergence arguments. |
| `DerivedCategory.DerivedCompletion.FilteredSpectralSequence.spec` | The specification certifies that selected bundled data realizes the existential theorem. |

Choice is isolated in the data structure and audited by `spec`; page and target isomorphisms are
concrete fields, while completeness is Prop-valued. This prevents theorem proofs from silently
selecting computational spectral-sequence data.
