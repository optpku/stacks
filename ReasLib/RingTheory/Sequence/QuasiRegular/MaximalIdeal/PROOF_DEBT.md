# Proof debt and API rationale: `QuasiRegular.MaximalIdeal`

The owner is deliberately a single proposition-valued theorem.  The sequence,
module, maximal ideal, and membership predicate are already canonical data, so
there is no new carrier, map, instance, or witness to hide behind `sorry`.

| Declaration | Layer | Design reason |
| --- | --- | --- |
| `RingTheory.Sequence.IsQuasiRegular.isRegular_of_mem_maximalIdeal` | reusable local upgrade | Put the Noetherian-local maximal-ideal criterion beside `IsQuasiRegular`, eliminating a reverse dependency from Chap15 while preserving the source's `Nontrivial M`, finite-module, and pointwise maximal-ideal assumptions. |

The proof is deferred as a Prop obligation only.  The intended route is the
weakly-regular criterion followed by `IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal`;
that route changes no public data.  The source file
`stacks_project/Chap10/Lemma_10_69_6.lean` remains a labeled recall, and
`stacks_project/Chap15/Lemma_15_30_7.lean` consumes this owner directly.

## Proof-unit manifest

| Proof unit | File | Status |
| --- | --- | --- |
| `RingTheory.Sequence.IsQuasiRegular.isRegular_of_mem_maximalIdeal` | `ReasLib/RingTheory/Sequence/QuasiRegular/MaximalIdeal.lean` | `:= sorry` (Prop debt) |
