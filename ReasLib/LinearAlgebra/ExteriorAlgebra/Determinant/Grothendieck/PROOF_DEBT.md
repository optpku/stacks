# Proof Debt: Determinant on Projective K0

This manifest covers the determinant homomorphism on the projective Grothendieck group for tag
`0AFX`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `CategoryTheory.ModuleCat.K0.Projective.relations_le_ker_det` | Evaluate the determinant class on each generating short-exact relation, use the canonical determinant tensor equivalence, and translate tensor multiplication to addition in `Additive (CommRing.Pic R)`. | `:= sorry` relation-kernel proposition |
| `CategoryTheory.ModuleCat.K0.Projective.det_of` | Apply the quotient-lift and free-abelian-group computation rules to a projective generator. | `:= sorry` computation proposition |

## Data audit

`detClass` is the explicit Picard class of the determinant module.  `det` is the explicit
Grothendieck-group quotient lift, with well-definedness supplied by `relations_le_ker_det`; no map
is selected by a whole-declaration `sorry`.
