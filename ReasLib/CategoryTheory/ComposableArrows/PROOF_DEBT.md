# Proof Debt: Composable Rows

The leaves in this directory extend Mathlib's canonical
`CategoryTheory.ComposableArrows` representation. `zeroPrecomp`,
`zeroPrecomp.map`, and `zeroPrecomp.functor` have explicit recursive object and
morphism payloads; only the following proposition-level laws are deferred.

| Owner leaf | Deferred proposition-level API |
|---|---|
| `Complex` | `natAddLEFunctor_obj_isComplex`, `IsComplex.δ₀`, `IsComplex.δlast`, `isComplex_precomp`, and `isComplex_precomp_zero` |
| `ZeroPrecomp` | `IsComplex.zeroPrecomp` |
| `ZeroPrecomp/Map` | the zero square, component formulas, and identity/composition laws for `zeroPrecomp.map` |
| `ZeroPrecomp/Functor` | object/map computations, the zero-fold identity comparison, and successor compatibility with `δ₀Functor` |
