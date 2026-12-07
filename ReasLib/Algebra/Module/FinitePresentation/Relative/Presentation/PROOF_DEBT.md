# Proof Debt: Presentation Independence

| API | Proof route |
|---|---|
| `Module.FinitePresentationRelativeTo.iff_overEveryPolynomialPresentation` | Compare two finite polynomial presentations through a common refinement; the converse specializes to one finite-type presentation. |
| `Module.FinitePresentationRelativeTo.overPolynomialPresentation` | Project the forward direction of the polynomial-presentation characterization. |
| `Module.FinitePresentationRelativeTo.iff_overAnyFinitelyPresentedCover` | Refine a finitely presented cover by a polynomial presentation and compose the cover maps. |
| `Module.FinitePresentationRelativeTo.overAnyFinitelyPresentedCover` | Project the forward direction of the finitely-presented-cover characterization. |

All four declarations are proposition-valued presentation-comparison theorems. They do not select
a canonical presentation or expose a `Classical.choice` datum.
