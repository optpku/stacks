# Chain-complex depth: proof debt

The public theorem uses the canonical `ChainComplex.IsTermwiseFinite` and
`ChainComplex.IsBoundedLE` predicates. Its depth hypothesis is restricted to
the tail actually used by the acyclicity argument, and it does not ask that
degree `i` be nonexact: that hypothesis played no role in the argument.

The owner introduces no local instances, local notation, auxiliary concrete
kernel model, or chapter dependency.

## Exact proof-unit manifest

The following declaration has body exactly `:= sorry`:

| Owner file | Declaration | Remaining argument |
| --- | --- | --- |
| `ChainComplex.lean` | `ChainComplex.moduleDepth_homology_ge_one` | Propagate the tail depth bounds through the canonical kernel-image short exact rows and transport the final quotient bound to `C.homology i`. |
