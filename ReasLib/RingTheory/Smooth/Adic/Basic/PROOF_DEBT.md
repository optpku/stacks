# Adic formal smoothness: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.formally_smooth_for_adic` | Specializes topological formal smoothness to the discrete source and the target ideal's canonical adic topology. |
| `RingHom.formally_smooth_for_adic_iff` | Exposes the installed topologies explicitly for rewriting and source compatibility. |
| `RingHom.formally_smooth_for_adic_of_le` | Records monotonicity when the target ideal is enlarged. |

The predicate is an abbreviation and introduces no second lifting
implementation. Its local topology bindings prevent callers from supplying
unrelated ambient topologies. The ideal remains explicit because different
adic structures on the same target are genuine mathematical inputs.

All declarations are Prop-valued; no lift or topology is selected as data.

## Exact proof-unit manifest

The following two declarations in
`ReasLib/RingTheory/Smooth/Adic/Basic.lean` have bodies exactly `:= sorry`:

1. `RingHom.formally_smooth_for_adic_iff`
2. `RingHom.formally_smooth_for_adic_of_le`
