# API Rationale: Lemma 15.125.8

| Recalled API | Design reason |
|---|---|
| `Submodule.freeOfFiniteOfIsBezout` | A finite submodule of a finite free module over a Bezout domain is free, the submodule-level structural primitive. |
| `Module.FinitePresentation.torsionQuotientFree` | For a finitely presented module, quotienting by torsion gives a free module. |
| `Module.FinitePresentation.torsionSplit` | The torsion submodule splits off, exposing a retraction without choosing a decomposition globally. |
| `Module.FinitePresentation.existsTorsionCyclicRetract` | The torsion part admits a finite cyclic retract presentation suited to classification. |
| `Module.IsTorsionFree.freeOfFiniteOfIsBezout` | A finite torsion-free module is free, the module-level consequence of the submodule theorem. |
| `Module.Finite.torsionQuotientFree` | The finite-module convenience removes finite-presentation bookkeeping where it follows from the ambient hypotheses. |
| `Module.Finite.torsionSplit` | The corresponding splitting theorem serves callers carrying only a finite-module instance. |

Submodule, finitely presented, torsion-free, and finite-module entry points reflect genuinely
different available hypotheses.  Splittings and cyclic presentations remain existential because
their complements and generators are noncanonical.
