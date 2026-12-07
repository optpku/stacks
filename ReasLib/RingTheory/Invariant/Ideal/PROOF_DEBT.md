# Proof debt: stable ideals for invariant actions

`Ideal.IsStable` is the transparent predicate `∀ g, g • I = I`; it carries no witness or
choice-based data.

| Declaration | Proof body | Status |
| --- | --- | --- |
| `Ideal.isStable_iff_le_stabilizer` | `:= sorry` | pending |
| `Ideal.isStable_subgroup_iff_le_stabilizer` | `:= sorry` | pending |

Both rows are order-theoretic bridges to `MulAction.stabilizer`, using
`MulAction.mem_stabilizer_iff` after unfolding subgroup containment.
