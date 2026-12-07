# Proof Debt: Change-of-rings tensor counterexample

This leaf owns the explicit rings and derived objects for tag `08YT`; only their algebraic and
homological properties are deferred.

## API design reasons

| Owner API | Kind | Design reason |
|---|---|---|
| `baseRing` | transparent ring abbreviation | Fixes the `Fin 2` coordinate convention once while delegating polynomial construction to `MvPolynomial`. |
| `targetRing` | transparent quotient abbreviation | Makes `k[x,y]/(xy)` explicit through `Ideal.Quotient`; it is not an existentially selected example. |
| `x`, `y` | explicit quotient classes | Give canonical named generators for the relation and Koszul formulas. |
| `quotientObject`, `regularObject` | explicit derived objects | Use the canonical degree-zero ModuleCat embedding for `A/(x)` and `A`; no derived representative is selected. |
| `x_mul_y_eq_zero`, `y_mul_x_eq_zero` | algebraic laws | Keep both orientations available without forcing clients to unfold quotient membership. |
| the two `IsIsomorphic` theorems | homological calculations | State the observable models of the two tensor orders while reusing the powered-Koszul and biproduct owners. |
| `not_isomorphic` | final warning | States the source conclusion directly as a proposition about the two explicit objects. |

`Nontrivial k` is required only for the three homological conclusions: the warning collapses over
the zero ring, while all ring and object data and the quotient relations are still meaningful.
No global notation or alternate algebra instance is introduced.

## Proof-unit manifest

The following declarations in
`ReasLib/Algebra/Homology/DerivedCategory/ModuleCat/Tensor/ChangeOfRings/Counterexample.lean` have
body exactly `:= sorry`:

- `x_mul_y_eq_zero` and `y_mul_x_eq_zero`;
- `quotientRestrictedTensorRegular_iso_koszulStage`;
- `regularRestrictedTensorQuotient_iso_shiftBiproduct`;
- `not_isomorphic`.

The six concrete declarations `baseRing`, `targetRing`, `x`, `y`, `quotientObject`, and
`regularObject` are explicit abbreviations. Their axiom audit must contain no direct `sorryAx`.
