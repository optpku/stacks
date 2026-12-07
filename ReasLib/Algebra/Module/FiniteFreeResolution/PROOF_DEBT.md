# Proof Debt: Finite free resolutions of prescribed length

## API design reasons

| Owner API | Design reason |
|---|---|
| `Module.HasLengthFiniteFreeResolution` | Defines length zero as finite generation and length `n+1` by one finite free cover whose kernel has length `n`. The free module, structures, and map are existential inside `Prop`, so no resolution is selected. |
| `Module.hasLengthFiniteFreeResolution_succ_iff` | Exposes the recursive successor clause as a stable theorem for induction without forcing callers to unfold the recursive definition. |

`R`, `M`, and the length are explicit mathematical inputs; module structures remain instances.
Only `Module.hasLengthFiniteFreeResolution_succ_iff` has body exactly `:= sorry`. The recursive
predicate is explicit logical data and contains no theorem placeholder.
