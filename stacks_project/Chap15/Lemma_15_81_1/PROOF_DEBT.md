# API Rationale: Lemma 15.81.1

| Recalled API | Design reason |
|---|---|
| `FinitePresentationRelativeTo.iff_overEveryPolynomialPresentation` | Presentation-independent characterization using every finite polynomial presentation. |
| `FinitePresentationRelativeTo.iff_overAnyFinitelyPresentedCover` | Equivalent formulation through an arbitrary finitely presented algebra cover. |
| `FinitePresentationRelativeTo.overPolynomialPresentation` | Direct eliminator for one chosen polynomial presentation. |
| `FinitePresentationRelativeTo.overAnyFinitelyPresentedCover` | Direct eliminator for one chosen finitely presented cover. |

The iff theorems provide invariant formulations, while the eliminators avoid repeated projections from
those equivalences in downstream proofs.
