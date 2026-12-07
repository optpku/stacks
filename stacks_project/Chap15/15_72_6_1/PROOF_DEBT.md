# API Rationale: Equation 15.72.6.1

| Recalled API | Design reason |
|---|---|
| `Module.Differential.betaDifferential_apply` | Exact source-indexed three-term formula with the `M`, `L`, and `K` contributions and their signs. |
| `Module.Differential.outerDifferential_apply` | More reusable formula before specializing the indices to `p + s = n`. |
| `CochainComplex.HomComplex.δ_eq_post_add_pre` | Generic preadditive-category decomposition underlying the concrete module calculation. |

The hierarchy preserves a generic differential identity, a module evaluation identity, and the
source equation as three views rather than one oversized theorem.
