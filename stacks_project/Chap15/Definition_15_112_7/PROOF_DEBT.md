# API Rationale: Definition 15.112.7

| Recalled API | Design reason |
|---|---|
| `typed specialization of DVR.Field.IsUnramified` | The source check records unramifiedness for an explicit DVR, fraction field, and finite separable overfield. |
| `typed specialization of DVR.Field.IsTamelyRamified` | The tame predicate adds the branchwise prime-to-residue-characteristic condition. |
| `typed specialization of DVR.Field.IsTotallyRamified` | The total predicate records the single-branch, full-ramification behavior. |
| `DVR.Field.IsUnramified` | The invariant field predicate quantifies over integral-closure branches without selecting one. |
| `DVR.Field.IsTamelyRamified` | Tame ramification is separately named because it weakens unramifiedness in a residue-characteristic-sensitive way. |
| `DVR.Field.IsTotallyRamified` | Total ramification is an independent branch/residue condition, not part of the tame hierarchy. |
| `DVR.Field.PrimeToResidueChar` | The arithmetic condition on ramification index is isolated for branchwise reuse. |
| `DVR.Field.IsUnramified.spec` | The predicate exposes the exact branchwise ramification-index and residue-separability facts. |
| `DVR.Field.IsUnramified.iff_forall` | The universal characterization supports rewriting over all integral-closure primes. |
| `DVR.Field.IsUnramified.isUnramifiedAt` | A global field predicate projects to the local branch property. |
| `DVR.Field.IsUnramified.iff_forall_isUnramifiedAt` | The local/global equivalence makes the localization-level API canonical. |
| `DVR.Field.IsTamelyRamified.spec` | The tame predicate's branchwise data are exposed without unfolding it. |
| `DVR.Field.IsTamelyRamified.iff_forall` | Tameness is characterized uniformly over every branch. |
| `DVR.Field.IsTotallyRamified.spec` | The total predicate projects its unique branch and ramification/residue conditions. |
| `DVR.Field.IsTotallyRamified.iff_forall` | The universal form supports tower and base-change arguments. |

The fraction-field model remains explicit because it is chosen data.  Global predicates quantify over
branches; `spec` and `iff_forall` expose local conditions without selecting a prime.  The three
ramification notions remain independent canonical propositions.
