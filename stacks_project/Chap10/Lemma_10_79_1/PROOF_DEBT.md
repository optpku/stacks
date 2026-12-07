# API rationale: Lemma 10.79.1

| Source surface | Reusable owner and reason |
| --- | --- |
| Localized surjectivity locus | `LinearMap.surjectiveLocus`; the cokernel support is the intrinsic owner, so the chapter set comprehension is only a deprecated bridge. |
| Residue-field fiber locus | `LinearMap.fiberSurjectiveLocus`; it uses `LinearMap.baseChange` and `Ideal.Fiber`, while `rTensor` remains a compatibility view. |
| Finite target assumption | The reusable fiber/open theorems require only `Module.Finite R (N ⧸ φ.range)`, which is the mathematically relevant hypothesis. The source-facing bridges retain `[Module.Finite R N]` verbatim. |
| Open locus and basic-open criterion | `LinearMap.isOpen_surjectiveLocus` and the symmetric `basicOpen_subset_surjectiveLocus_iff` are shared APIs; the latter needs no finiteness. |
| Existing chapter names | Kept as deprecated statement-only bridges because `Chap10/10.79.2`, `10.79.4`, and Chap15 currently import them. No ReasLib declaration imports a chapter. |

All new proof bodies are statement-stage debt (`:= sorry`).  The owner files contain only explicit
locus data and atomic bridge statements, with `#check` and `#print axioms` adjacent to key objects.
