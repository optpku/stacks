# API rationale: principal quotients and Krull dimension

| API | Design reason | Intended proof |
|---|---|---|
| `ringKrullDim_le_ringKrullDim_quotient_span_singleton_succ_of_mem_jacobson` | Jacobson-radical membership is the actual global hypothesis behind the local-ring bound.  Keeping it in the core makes the theorem reusable for nonlocal rings. | Specialize `Module.supportDim_le_supportDim_quotSMulTop_succ_of_mem_jacobson` to the regular module and transport `x • ⊤` to `Ideal.span {x}`. |
| `ringKrullDim_quotient_span_singleton_succ_le_ringKrullDim_of_notMem_minimalPrimes` | This is the logically independent inequality supplied by minimal-prime avoidance.  It does not need Noetherianity or a local-ring structure, so those assumptions are deliberately absent. | Specialize `Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes` and transport the quotient. |
| `ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes_of_mem_jacobson` | The equality API combines the two weakest independent hypotheses and follows Mathlib's orientation `dim (R/(x)) + 1 = dim R`. | Apply antisymmetry to the preceding two bounds. |
| `ringKrullDim_le_ringKrullDim_quotient_span_singleton_succ` | This is the source-facing local specialization.  It keeps maximal-ideal notation out of the global owner. | Use `IsLocalRing.ringJacobson_eq_maximalIdeal` in the Jacobson-radical theorem. |
| `ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes` | This is the local equality used by later dimension arguments.  Its orientation matches the surrounding Mathlib family. | Specialize the global equality via the local Jacobson-radical identity. |

The owner depends only on Mathlib's Krull-dimension regular-element leaf and never imports a
chapter.  The chapter retains the former `add_one` names solely as deprecated compatibility
bridges.
