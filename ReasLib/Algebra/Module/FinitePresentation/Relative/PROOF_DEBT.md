# Proof Debt: Relative Finite Presentation

| API | Proof route |
|---|---|
| `Module.FinitePresentationRelativeTo.finiteType` | Descend finite type along the surjective finite-variable polynomial presentation stored by the predicate. |
| `Module.FinitePresentationRelativeTo.finitePresentation` | Transport module finite presentation from the witness polynomial ring to the ambient finite-type algebra. |

Both deferred declarations are proposition-valued. The predicates
`Module.FinitePresentationAlong` and `Module.FinitePresentationRelativeTo` are explicit definitions;
their maps and witness shape are not supplied by a declaration-level placeholder.
