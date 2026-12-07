# API Rationale: Lemma 15.83.8

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.isMPseudoCoherentRelativeTo_iff_restrictScalars_of_surjective` | Primitive bounded restriction bridge for a surjective change of rings. |
| `CategoryTheory.DerivedCategory.isPseudoCoherentRelativeTo_iff_restrictScalars_of_surjective` | Unbounded restriction bridge used by the same comparison chain. |
| `CategoryTheory.DerivedCategory.pseudoCoherent_tfae_of_surjective_of_flat_finitePresentation` | One coherent TFAE package for the five absolute, relative, and restricted pseudo-coherence formulations. |
| `CategoryTheory.DerivedCategory.mPseudoCoherent_tfae_of_surjective_of_flat_finitePresentation` | Bounded `m`-pseudo-coherent TFAE companion. |

The primitive iff bridges remain reusable independently.  The TFAE owners encode all pairwise
consequences once, avoiding a quadratic family of named equivalence theorems.
