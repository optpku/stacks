# Proof Debt: Relative Module Flatness

The relative predicate is transparent data-free infrastructure.  Its only deferred declaration
is the proposition-valued unfolding bridge below; no module, action, or ring map is chosen by
`sorry`.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Flat/Relative` | `Module.flatAlong_iff` | Unfold `Module.FlatAlong` and identify the induced `R`-module action with `Module.compHom M f`. |
