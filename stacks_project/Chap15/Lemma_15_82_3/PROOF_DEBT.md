# API Rationale: Lemma 15.82.3

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.CochainComplex.isMPseudoCoherentRelativeTo_iff_overSomePolynomialPresentation` | Existence-form presentation criterion for relative `m`-pseudo-coherence, retaining the chosen presentation as explicit witness data. |
| `CategoryTheory.CochainComplex.isPseudoCoherentRelativeTo_iff_overEveryPolynomialPresentation` | Presentation-independent universal criterion for relative pseudo-coherence. |
| `CategoryTheory.CochainComplex.isPseudoCoherentRelativeTo_iff_overSomePolynomialPresentation` | Existence-form companion used when one convenient polynomial presentation is available. |

The owner keeps the some/every distinction explicit instead of hiding a presentation choice in an
instance or in a chapter-specific definition.
