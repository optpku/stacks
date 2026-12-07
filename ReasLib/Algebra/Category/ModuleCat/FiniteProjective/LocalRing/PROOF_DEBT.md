# Proof Debt: Finite Projective Modules over Local Rings

This leaf contains only Prop-valued facts. The global freeness instance is
deliberately restricted to the carrier of a bundled `ModuleCat.FiniteProjective`
object, so it does not install the general finite-flat-to-free theorem as an
ambient search rule.

| Proof unit | Required mathematical content |
|---|---|
| `CategoryTheory.ModuleCat.FiniteProjective.instFree` | Use projective modules are flat, then apply `Module.free_of_flat_of_isLocalRing`. |
| `CategoryTheory.ModuleCat.FiniteProjective.finrank_add_of_shortExact` | Forget to `ModuleCat`, split the short exact sequence, and apply finite-rank additivity for finite free modules. |
