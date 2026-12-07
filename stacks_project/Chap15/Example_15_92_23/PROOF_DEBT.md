# API Rationale: Example 15.92.23

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.DerivedCompletion.existsCohomologySpectralSequence` | The bounded truncation-filtration spectral sequence is first established by a Prop-valued existence theorem. |
| `DerivedCategory.DerivedCompletion.CohomologySpectralSequence` | The selected structure packages all comparison data for the cohomology specialization coherently. |
| `DerivedCategory.DerivedCompletion.CohomologySpectralSequence.pageTwoIso` | The second page is explicitly identified with completed cohomology, the computational content of the example. |
| `DerivedCategory.DerivedCompletion.CohomologySpectralSequence.targetIso` | The abutment is explicitly identified with cohomology of the derived completion. |
| `DerivedCategory.DerivedCompletion.CohomologySpectralSequence.pageIsDerivedComplete` | Derived completeness of every page is exposed independently for downstream degeneration arguments. |
| `DerivedCategory.DerivedCompletion.CohomologySpectralSequence.spec` | The specification proves the selected data satisfies the source and convergence requirements. |

As in the filtered owner, existential mathematics precedes selected concrete data. The specialized
structure starts at page two because truncation filtration identifies completed cohomology there;
it does not duplicate the generic filtered spectral-sequence implementation.
