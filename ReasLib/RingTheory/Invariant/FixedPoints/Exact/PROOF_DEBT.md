# Proof debt: exactness of finite-group fixed points

This leaf owns the ring-level Reynolds argument.  No averaging operator is exposed as chosen
public data: the only pending obligations are the unit criterion and surjectivity proposition.

| Declaration | Proof body | Status |
| --- | --- | --- |
| `FixedPoints.isUnit_iff` | `:= sorry` | pending |
| `MulSemiringActionHom.fixedPoints_surjective_of_isUnit_card` | `:= sorry` | pending |

The second proof installs a finite enumeration only locally.  Its public surface remains `[Finite G]`
and uses `Nat.card G`, so no noncanonical `Fintype G` escapes into downstream instance search.
