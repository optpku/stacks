# API Rationale: Lemma 15.4.2

| Recalled API | Design reason |
|---|---|
| `Ideal.AssociatedGraded.Cokernel.equiv (typed perturbation)` | The typed source check confirms the canonical graded equivalence has exactly the perturbed cokernel modules and Jacobson hypotheses of the lemma. |
| `Ideal.AssociatedGraded.Cokernel.pieceEquiv` | The degreewise equivalence is the primitive local comparison before assembling the graded module. |
| `Ideal.AssociatedGraded.Cokernel.equiv` | The assembled linear equivalence is the reusable owner-level statement. |
| `Ideal.AssociatedGraded.Cokernel.equiv_lof` | The action formula on homogeneous generators gives the computation rule without unfolding quotient representatives. |

Degreewise construction, assembled equivalence, and generator formula are separate layers.  The
facade's typed check records only source specialization and adds no parallel data.
