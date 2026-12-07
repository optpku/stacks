# API Rationale: Lemma 15.115.5

| Recalled API | Design reason |
|---|---|
| `DVR.Field.IsTamelyRamified.IsTamelyRamifiedOnTower` | The branchwise tower hypothesis is named so tameness can be checked on every upper integral-closure branch without fixing an enumeration. |
| `DVR.Field.IsTamelyRamified.ofTameOnIntegralClosureTower` | The source-facing theorem packages composition of tame ramification through the integral-closure tower. |

The branchwise residue and ramification ingredients remain implementation details of the ReasLib
owner.  Branches remain quantified rather than chosen, preserving symmetry of the normalization
and avoiding noncanonical product decompositions.
