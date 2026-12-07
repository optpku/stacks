# API Rationale: Lemma 15.116.3

| Recalled API | Design reason |
|---|---|
| `DVR.BaseChange.tensorField_of_weaklyUnramified_of_totallyRamified` | Weakly unramified and totally ramified extensions have a field tensor product, the generic-fiber fact behind uniqueness of the base-change branch. |
| `DVR.BaseChange.integralClosure_isDVR_of_totallyRamified` | The normalization of that field tensor product is packaged as a DVR, enabling local extension APIs. |
| `DVR.BaseChange.target_isDomain_of_weaklyUnramified_of_totallyRamified` | Domain structure of the target normalization is exposed independently of the stronger DVR conclusion. |
| `DVR.BaseChange.target_isDVR_of_weaklyUnramified_of_totallyRamified` | The target DVR theorem is the local structural endpoint used by ramification computations. |
| `DVR.BaseChange.weakSolution_of_weaklyUnramified_of_totallyRamified` | The structural hypotheses are packaged directly into the canonical weak-solution conclusion. |
| `DVR.BaseChange.WeaklyUnramifiedTower` | The tower predicate names the repeated weakly unramified hypotheses without installing proof-local extensions globally. |
| `DVR.BaseChange.WeaklyUnramifiedTower.spec` | The specification theorem extracts the component extension facts while keeping the tower representation abstract. |

Generic-fiber fieldness, domain and DVR normalization, and the solution conclusion are distinct
levels of strength.  The tower bundle is retained only where several compatible extensions are
needed; simple callers can use the direct theorem.
