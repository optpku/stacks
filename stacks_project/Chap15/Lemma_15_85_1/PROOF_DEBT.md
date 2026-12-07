# API Rationale: Lemma 15.85.1

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.TwoTerm.cohomology_projective_iff_extOne_vanishes` | General module-test criterion relating projectivity of degree-zero cohomology to pointwise `Ext^1` vanishing. |
| `CategoryTheory.DerivedCategory.TwoTerm.cohomology_projective_extOne_tfae_of_noetherian` | Noetherian finite-test refinement packaged as one TFAE rather than several pairwise equivalences. |
| `CategoryTheory.DerivedCategory.TwoTerm.cohomology_projective_iff_extOneFunctor_isZero` | Functor-level zero criterion for categorical consumers that already use the Ext functor. |

Pointwise and functor-level forms share the same mathematical root but serve different calling
conventions; neither definition selects an Ext representative.
