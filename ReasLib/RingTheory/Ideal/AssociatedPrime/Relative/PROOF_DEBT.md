# Proof Debt: Relative Associated Primes

The set `relativeAssassin` is explicit data and must remain free of `sorryAx`.
Only the two proposition-valued membership views below carry proof debt.

| Proof unit | Required mathematical content |
| --- | --- |
| `mem_relativeAssassin_iff` | Unfold `relativeAssassin`; the result is definitional. |
| `mem_relativeAssassin_iff_fiber` | Transport `associatedPrimesOfModule` across the canonical fiber-module linear equivalence. Once its concurrent owner is available, reuse `Ideal.Fiber.tensorModuleEquiv` from `ReasLib.RingTheory.RingHom.Fiber.Module`; do not reconstruct the tensor comparison locally. |
