# API Rationale: Definition 15.116.1

| Recalled API | Design reason |
|---|---|
| `IsWeakSolutionFor` | The global weak-solution predicate states ramification elimination over every normalization branch and is the canonical owner for Epp-style statements. |
| `DVR.BaseChange.Branch.IsWeakSolution` | The branch predicate isolates the local weakly unramified condition before universal quantification over branches. |
| `DVR.BaseChange.Branch.IsSolution` | A full solution branch records the required formal-smoothness behavior on the same canonical branch data. |
| `DVR.BaseChange.Branch` | A branch bundles compatible maximal ideals and their localized DVR extension, the exact local data solutions quantify over. |
| `IsSolutionFor` | The global solution predicate quantifies the full branch condition without selecting or ordering branches. |
| `IsSeparableSolutionFor` | The separable solution predicate records the stronger generic-field hypothesis separately from ordinary solutions. |
| `IsWeakSolutionFor.branch_spec` | The branch specification extracts the local weak property for one canonical branch. |
| `IsWeakSolutionFor.iff_forall_ideals` | The idealwise equivalence lets callers reason directly with maximal ideals when no branch bundle is available. |
| `IsWeakSolutionFor.iff_map_maximalIdeal` | Mapping the maximal ideal gives a compact criterion in the local single-branch situation. |
| `IsSolutionFor.branch_spec` | The full-solution branch specification exposes the local conclusion without unfolding the global quantifier. |
| `IsSolutionFor.iff_forall_ideals` | The idealwise full-solution criterion mirrors the weak interface and supports proofs built from explicit normalization primes. |

Branch structures are concrete local data; weak, full, and separable solution predicates are
logically distinct global properties.  Both branchwise and idealwise views are public because
normalization arguments naturally produce either representation.  No API chooses a branch.
