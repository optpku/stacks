# Proof Debt: Determinants of Finite-Projective Modules

This manifest covers the split-presentation determinant owner for tag `0FJF`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `LinearMap.nonempty_splitFreePresentation` | Package the rank, projection, section, and split equation supplied by `Module.Finite.exists_comp_eq_id_of_projective`. | `:= sorry` existence proposition |
| `LinearMap.splitFreePresentation_spec` | Unfold the chosen presentation and project the split equation from the Mathlib choice specification. | `:= sorry` specification proposition |
| `LinearMap.det_lift_independent` | Stabilize two presentations, compare their complementary block lifts, and apply `LinearMap.det_one_add_comp_comm` with both split equations. | `:= sorry` independence proposition |
| `LinearMap.projectiveDet_of_presentation` | Unfold `projectiveDet` and apply presentation independence between the canonical and supplied presentations. | `:= sorry` computation proposition |
| `LinearMap.lift_add_comp` | Expand the explicit lift, distribute and reassociate composition, and simplify with both presentation split equations. | `:= sorry` computation proposition |
| `LinearMap.projectiveDet_id_add_comp` | Rewrite both projective determinants through split presentations and reduce to `LinearMap.det_one_add_comp_comm` for free modules. | `:= sorry` proposition |
| `LinearMap.projectiveDet_eq_det_of_free` | Use a finite basis presentation, identify the lift with the basis conjugate of the endomorphism, and apply ordinary determinant invariance. | `:= sorry` comparison proposition |
| `LinearMap.projectiveDet_id` | Simplify the explicit presentation lift of the identity and apply `LinearMap.det_id`. | `:= sorry` computation proposition |

## Data audit

`SplitFreePresentation` exposes its finite rank, projection, section, and split law.  The canonical
`splitFreePresentation` explicitly selects exactly the witnesses provided by Mathlib's
`Module.Finite.exists_comp_eq_id_of_projective`, while `splitFreePresentation_spec` hides the choice
behind a named contract.  `SplitFreePresentation.lift` and `projectiveDet` are explicit formulas.
No non-Prop datum has a whole-declaration `sorry`; deferred debt is confined to existence,
independence, and computation propositions.
