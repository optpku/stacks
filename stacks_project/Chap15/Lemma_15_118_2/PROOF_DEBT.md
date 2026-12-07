# API Rationale: Lemma 15.118.2

| Recalled API | Design reason |
|---|---|
| `ModuleCat.Invertible.tfae` | The TFAE packages tensor invertibility, rank-one finite local freeness, and a tensor-unit witness without privileging one criterion. |
| `Module.Invertible.tensorInverseEquivDual` | Any chosen tensor inverse is canonically linearly equivalent to the dual, identifying noncanonical inverse data with a standard module. |
| `Module.Invertible.instFiniteLocallyFreeOfRankOne` | Invertibility canonically supplies the finite locally free rank-one instance consumed by local-rank APIs. |
| `Module.Invertible.of_finiteLocallyFreeOfRank_one` | The converse constructor turns the geometric rank-one condition into module invertibility. |
| `Module.Invertible.iff_finiteLocallyFreeOfRank_one` | The direct equivalence is the ergonomic property-level interface when callers do not need the full TFAE. |

TFAE, two implication directions, and a direct iff coexist for distinct proof styles.  A tensor
inverse may be chosen locally, but the public comparison targets the canonical dual module.
