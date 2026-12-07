# Adic formal smoothness and completion: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.AdicContinuous.formallySmooth_tfae` | Uses the algebraic `AdicContinuous` proof to compare the original map, postcomposition with target completion, and the induced completion map. |
| `RingHom.formally_smooth_for_adic_tfae_completion_invariance` | Gives the topology-facing form for callers that hold an explicit continuity proof rather than an `AdicContinuous` witness. |

Both statements use `List.TFAE` because the three completion forms are
symmetric. Finite generation is attached separately to the source and target
ideals, and the target completion ideal is the canonical mapped ideal `K`.
The actual completion maps remain explicit data owned by
`ReasLib.RingTheory.AdicCompletion.Map`; this leaf only proves Prop-valued
invariance.

## Exact proof-unit manifest

The following two declarations in
`ReasLib/RingTheory/Smooth/Adic/Completion.lean` have bodies exactly `:= sorry`:

1. `RingHom.AdicContinuous.formallySmooth_tfae`
2. `RingHom.formally_smooth_for_adic_tfae_completion_invariance`
