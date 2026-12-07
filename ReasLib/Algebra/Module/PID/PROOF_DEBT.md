# Proof debt: finite modules over principal ideal domains

This manifest tracks the source-shaped classification bridge deferred in
`ReasLib.Algebra.Module.PID`.

| Declaration | Proof route | Status |
|---|---|---|
| `Module.exists_equiv_free_prod_directSum_principalQuotients` | Repackage Mathlib's prime-power decomposition, rewrite its cyclic ideals as `principalIdeal`, and retain the existing linear equivalence. | `:= sorry` |

The decomposition is genuinely noncanonical, so its finite index, generators,
and linear equivalence remain existential rather than being selected publicly.
