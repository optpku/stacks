# Proof Debt: Covers of Ideal-Power Torsion Modules

The index, source, summand maps, assembled linear map, and cover morphism are explicit data. The
well-definedness of the quotient summand map is discharged directly from Mathlib's
`Submodule.mem_torsionBySet_iff`, so the concrete data path has no `sorryAx` dependency. The
remaining rows are proof obligations for the reusable API and its structural properties.

| Proof unit | Required mathematical content |
|---|---|
| `ModuleCat.IdealPower.Cover.pow_le_ker_toSpanSingleton` | **Resolved:** unpack `p.2.2` with Mathlib's `Submodule.mem_torsionBySet_iff` to show that `I ^ n` kills the indexed element. |
| `ModuleCat.IdealPower.Cover.summandMap_mk` | Compute the quotient lift on a representative. |
| `ModuleCat.IdealPower.Cover.ι_π` | Apply the universal-property computation rule for `DirectSum.toModule`. |
| `ModuleCat.IdealPower.Cover.source_torsion` | Combine torsion of each positive-power quotient with closure under arbitrary direct sums. |
| `ModuleCat.IdealPower.Cover.π_epi` | For each element of a torsion module, choose its existing positive-power witness as an index and use the class of `1` in that summand. |
| `ModuleCat.IdealPower.Cover.kernel_torsion` | Use closure of ideal-power torsion under submodules, applied to the kernel inclusion into the torsion cover source. |
