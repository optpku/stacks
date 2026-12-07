# Proof debt: fixed-point subrings and orbit polynomials

`FixedPoints.subring_isInvariant`, `MulSemiringActionHom.fixedPoints`, and
its subtype compatibility law are explicit constructions with existing
proofs.  The two deferred declarations are:

| Declaration | Proof body | Status |
| --- | --- | --- |
| `FixedPoints.subring_isIntegral` | `:= sorry` | pending |
| `MulSemiringActionHom.exists_monic_map_eq_orbit` | `:= sorry` | pending |

The latter is a genuine polynomial-existence proposition; no polynomial is
published through a choice-based data definition.
