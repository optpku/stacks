# API Rationale: Lemma 15.96.7

| Recalled API | Design reason |
|---|---|
| `HomologicalComplex.Bockstein.cyclesLift_iff_operator_eq_zero` | The iff identifies liftability of cycles exactly with vanishing of the Bockstein operator, retaining both directions. |
| `HomologicalComplex.Bockstein.cyclesLift_of_torsionBy_eq_bot` | Vanishing of the relevant torsion submodule is a practical sufficient condition and is exposed as a one-way corollary. |

The exact iff remains the owner core; the torsion-free corollary removes repeated submodule
bookkeeping for applications. Neither lift witnesses nor torsion proofs are installed as instances.
