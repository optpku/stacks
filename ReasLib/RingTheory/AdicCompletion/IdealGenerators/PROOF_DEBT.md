# Adic ideal-generator API proof debt

The owner leaf `IdealGenerators.lean` separates the reusable 090S/090T
interfaces from the chapter's source names. All owner statements are
proposition-valued and use `:= sorry` at the statement stage; no computational
datum is hidden behind a placeholder.

The leaf lives under `RingTheory/AdicCompletion`, matching Mathlib's ownership
of `IsPrecomplete`, `IsAdicComplete`, and `AdicCompletion.of`. It deliberately
does not live under `Topology/Adic`, whose existing ReasLib leaves own
topological-ring structures and ambient adic topologies.

## API rationale

| Owner declaration | Reuse | Design reason |
| --- | --- | --- |
| `IsPrecomplete.of_span_eq_of_generatorwise` | 5/5 | Places the finite-generator cofinality core under the canonical `IsPrecomplete` proposition namespace. The finite set `s` and span equality are explicit mathematical data, including the empty-generator case `Ideal.span (∅ : Set R) = ⊥`; `R`, `M`, and their algebraic structures remain inferable. |
| `AdicCompletion.surjective_of_span_eq_of_generatorwise` | 5/5 | Exposes the same generatorwise core through Mathlib's `AdicCompletion.of_surjective_iff` view. Its symmetric name records both the finite span and generatorwise hypotheses; no wrapper structure or chosen lift is exposed. |
| `IsAdicComplete.of_le_of_fg` | 5/5 | Packages ideal monotonicity at the complete-module predicate. `I.FG` is mathematically essential: descent from an arbitrary smaller ideal is false. The explicit `hM` term is intentional, so callers holding a proof do not need to install a proof-local completeness instance. |
| `IsAdicComplete.span_singleton_of_mem` | 5/5 | Eliminates repeated downstream glue: `f ∈ J` canonically supplies `Ideal.span ({f} : Set R) ≤ J`, and a principal ideal is finitely generated. It has two real Chap15 consumers and keeps those details out of their proofs. |

The old chapter names remain only in source files as deprecated bridges, so
legacy consumers do not create a ReasLib-to-Chap10 dependency. Clean consumers
use the owner names directly. No local instance or local notation is exposed.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
| --- | --- | --- | --- |
| `ReasLib/RingTheory/AdicCompletion/IdealGenerators.lean` | `IsPrecomplete.of_span_eq_of_generatorwise` | `:= sorry` | `pending` |
| `ReasLib/RingTheory/AdicCompletion/IdealGenerators.lean` | `AdicCompletion.surjective_of_span_eq_of_generatorwise` | `:= sorry` | `pending` |
| `ReasLib/RingTheory/AdicCompletion/IdealGenerators.lean` | `IsAdicComplete.of_le_of_fg` | `:= sorry` | `pending` |
| `ReasLib/RingTheory/AdicCompletion/IdealGenerators.lean` | `IsAdicComplete.span_singleton_of_mem` | `:= sorry` | `pending` |
| `stacks_project/Chap10/Lemma_10_96_7.lean` | `isPrecomplete_of_span_eq_of_generatorwise` | `:= sorry` | `source compatibility` |
| `stacks_project/Chap10/Lemma_10_96_7.lean` | `surjective_adicCompletion_of_span_eq_of_generatorwise_surjective` | `:= sorry` | `source compatibility` |
| `stacks_project/Chap10/Lemma_10_96_8.lean` | `isAdicComplete_of_le_of_fg` | `:= sorry` | `source compatibility` |

The source bridges preserve labels `090S` and `090T`. The monotonicity APIs
take an explicit completeness proof because this is the source and downstream
calling convention; this avoids temporary `letI` declarations without turning
a noncanonical proof term into ambient instance state.
