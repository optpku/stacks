# API rationale: linear-map surjectivity loci

| API | Design reason |
| --- | --- |
| `LinearMap.IsSurjectiveAt` and `surjectiveLocus` | The pointwise predicate and its set are the reusable mathematical object, matching Mathlib's `IsSmoothAt`/`smoothLocus` style. The locus is not hidden in a chapter theorem. |
| `LinearMap.IsFiberSurjectiveAt` and `fiberSurjectiveLocus` | Keep the residue-field view explicit while using the canonical `LinearMap.baseChange` map. This avoids making `rTensor` (which reverses the tensor factors) the owner. |
| `mem_surjectiveLocus_iff` and `mem_fiberSurjectiveLocus_iff` | Stable simp boundaries keep downstream proofs from unfolding set comprehensions or the pointwise predicate abbreviations. |
| `LinearMap.baseChange_surjective_iff_rTensor_surjective` | This tensor-order comparison is owned by `ReasLib.LinearAlgebra.TensorProduct.Surjective`, so every base-change argument can reuse it without importing support. The residue-field bridge here is only a specialization. |
| `localized_surjective_iff_notMem_support_coker` | The cokernel `N ⧸ φ.range` is the intrinsic owner; the result is valid without finiteness and directly composes with Mathlib's localized-cokernel theorem. |
| `fiber_surjective_iff_notMem_support_coker` | Finiteness is imposed only on the cokernel, the exact hypothesis needed for the finite-module residue-fiber support criterion. A finite target is a source-level specialization. |
| `surjectiveLocus_eq_compl_support_coker` and `fiberSurjectiveLocus_eq_compl_support_coker` | Provide both set-level views so downstream arguments can choose support, localization, or fiber language without re-expanding a long set comprehension. |
| `surjectiveLocus_eq_fiberSurjectiveLocus` | The Nakayama/support comparison is a named API bridge rather than repeated local `let` sets in Chap15. |
| `isOpen_surjectiveLocus` | Openness is derived from the closed support of the finite cokernel; the owner therefore assumes only finite cokernel, not finite target. |
| `basicOpen_subset_surjectiveLocus_iff` | The symmetric iff is more reusable than the source's one-way implication and follows from disjointness of a basic open with the cokernel support; no finite assumption is necessary. |
| `rTensor_surjective_iff_mem_fiberSurjectiveLocus` | A compatibility bridge for existing chapter code. It does not redefine the owner or force future users to use the noncanonical tensor-factor order. |

All theorem bodies are statement-stage proof debt.  The two locus definitions are explicit derived
data and have no chapter dependency; `#print axioms` is kept next to them to make their data
provenance visible.

## Proof-unit manifest

Every theorem-like declaration in the owner has body exactly `:= sorry`:

| Declaration | File |
|---|---|
| `LinearMap.mem_surjectiveLocus_iff` | `ReasLib/RingTheory/Module/Support/LinearMap.lean` |
| `LinearMap.mem_fiberSurjectiveLocus_iff` | `ReasLib/RingTheory/Module/Support/LinearMap.lean` |
| `LinearMap.localized_surjective_iff_notMem_support_coker` | `ReasLib/RingTheory/Module/Support/LinearMap.lean` |
| `LinearMap.fiber_surjective_iff_notMem_support_coker` | `ReasLib/RingTheory/Module/Support/LinearMap.lean` |
| `LinearMap.rTensor_surjective_iff_mem_fiberSurjectiveLocus` | `ReasLib/RingTheory/Module/Support/LinearMap.lean` |
| `LinearMap.surjectiveLocus_eq_compl_support_coker` | `ReasLib/RingTheory/Module/Support/LinearMap.lean` |
| `LinearMap.fiberSurjectiveLocus_eq_compl_support_coker` | `ReasLib/RingTheory/Module/Support/LinearMap.lean` |
| `LinearMap.surjectiveLocus_eq_fiberSurjectiveLocus` | `ReasLib/RingTheory/Module/Support/LinearMap.lean` |
| `LinearMap.isOpen_surjectiveLocus` | `ReasLib/RingTheory/Module/Support/LinearMap.lean` |
| `LinearMap.basicOpen_subset_surjectiveLocus_iff` | `ReasLib/RingTheory/Module/Support/LinearMap.lean` |
