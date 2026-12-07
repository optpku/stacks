# API Rationale: Lemma 15.116.4

| Recalled API | Design reason |
|---|---|
| `weakSolutionFor_of_weakSolutionFor_comp` | A weak solution for the composite descends to the first stage, stated at predicate level without reconstructing branches. |
| `solutionFor_of_solutionFor_comp` | The analogous full-solution descent is separate because it carries stronger local smoothness information. |
| `weakSolutionFor_comp_of_weakSolutionFor_of_reducedTensorProductFactors` | Weak solutions compose when every reduced tensor-product factor satisfies the branch condition, preserving the factorwise nature of normalization. |
| `solutionFor_comp_of_solutionFor_of_reducedTensorProductFactors` | The full-solution composition theorem keeps the stronger branch property separate from weak composition. |
| `DVR.BaseChange.IsWeakSolutionOnFactor` | The factor predicate packages weak behavior on an abstract product factor without choosing a global factor ordering. |
| `DVR.BaseChange.IsSolutionOnFactor` | The full factor predicate is a distinct strengthening used only where formal smoothness is required. |

Descent and composition are separate directions, and weak versus full solutions remain separate
strength levels.  Quantifying over reduced tensor factors avoids selecting a decomposition or
installing per-factor instances globally.
