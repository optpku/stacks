# API Rationale: Lemma 15.126.3

| Recalled API | Design reason |
|---|---|
| `IsLocalRing.IsSystemOfParameters.exists_cons_mem_maximalIdeal_pow_of_pos` | A positive power of the maximal ideal contains a new head element extending a tail to a system of parameters. |
| `IsLocalRing.IsSystemOfParameters.exists_cons_mem_maximalIdeal_pow` | The general convenience theorem handles all exponents, including the boundary case, in the same existential interface. |

The new parameter is noncanonical and therefore returned existentially.  Positive and unrestricted
exponent versions remain separate so the sharp theorem can retain its exact hypothesis.
