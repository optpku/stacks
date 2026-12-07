# Adic Hausdorff owner proof debt

`IsHausdorff.of_iInf_pow_smul_eq_bot` is the generic converse to Mathlib's
`IsHausdorff.iInf_pow_smul`. It is proposition-valued, so its statement-stage
proof is intentionally `:= sorry`; no data or witness is hidden behind the
placeholder.

The owner is under `RingTheory/AdicCompletion`, where Mathlib defines the
canonical `IsHausdorff` predicate. `Topology/Adic` remains reserved for
ambient topological-ring structures and adic topologies.

## API rationale

| Owner declaration | Reuse | Design reason |
| --- | --- | --- |
| `IsHausdorff.of_iInf_pow_smul_eq_bot` | 5/5 | The intersection equality is the source-facing presentation of the canonical `IsHausdorff` predicate. The owner has only the ambient commutative-ring/module assumptions; finite generation, completeness, and derived-category hypotheses stay in their respective layers. |
| `IsHausdorff.submodule` | 4/5 | Promotes the only nontrivial Hausdorff helper removed from Lemma 10.96.12 into the canonical predicate namespace. The ambient Hausdorff fact is an instance, while the submodule is an explicit mathematical object; no proof-local instance or chapter-specific quotient data is exposed. |

The converse is factored out because the same proof pattern occurs in
`Chap15/Proposition_15_92_5` and in the 031B finite-module completion route.
The 10.96.12 finite-quotient source bridge consumes the independent
`Module.Finite` owner directly and does not import this leaf.

## Proof-unit manifest

| File | Declaration / use | Body | Status |
| --- | --- | --- | --- |
| `ReasLib/RingTheory/AdicCompletion/Hausdorff.lean` | `IsHausdorff.of_iInf_pow_smul_eq_bot` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/Hausdorff.lean` | `IsHausdorff.submodule` | `:= sorry` | pending |
| `stacks_project/Chap15/Proposition_15_92_5.lean` | private `ModuleCat.isHausdorff_of_iInf_pow_smul_eq_bot` | `:= sorry` | proof-local source glue |
| `ReasLib/RingTheory/AdicCompletion/Finite.lean` | `IsAdicComplete.of_finite_of_iInf_pow_smul_eq_bot` | `:= sorry` | consumes Hausdorff criterion |
| `ReasLib/RingTheory/AdicCompletion/Finite.lean` | `Module.Finite.of_quotient_of_isHausdorff` | `:= sorry` | finite-quotient owner |
| `ReasLib/RingTheory/AdicCompletion/Finite.lean` | `Module.Finite.of_quotient_of_iInf_pow_smul_eq_bot` | `:= sorry` | source-form companion |
