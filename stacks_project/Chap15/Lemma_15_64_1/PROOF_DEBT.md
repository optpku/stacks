# Lemma 15.64.1 integration

This facade recalls stage-cohomology and finite-filtration convergence criteria for tag `0H7W` and
has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `FilteredComplex.StageCohomology.eventuallyVanishesAbove_of_acyclic` | This bridge converts the source's high-stage acyclicity hypothesis to the canonical cohomological vanishing predicate used by convergence machinery. |
| `FilteredComplex.StageCohomology.eventuallyStabilizesBelow_of_quasiIso` | The low-stage quasi-isomorphism hypothesis is separately converted to stabilization because it controls a different filtration direction. |
| `FilteredComplex.StageCohomology.associated_isBounded` | Boundedness of the associated spectral sequence is a focused consequence of the two stagewise predicates and can be consumed without convergence data. |
| `FilteredComplex.StageCohomology.Cohomology.isFinite` | The finite filtration on cohomology is exposed independently because downstream abutment arguments may not need the spectral-sequence comparison. |
| `FilteredComplex.StageCohomology.associated_converges` | This theorem owns the generic stagewise convergence implication and avoids rebuilding the convergence package in each chapter consumer. |
| `FilteredComplex.HasFiniteFiltrations.Convergence.converges` | The stronger finite-term-filtration specialization is already canonical and is recalled instead of adding a duplicate source theorem. |

Generic stagewise proof debt belongs to `ConvergenceCriteria`; the finite specialization remains in
the shared `Convergence` leaf.
