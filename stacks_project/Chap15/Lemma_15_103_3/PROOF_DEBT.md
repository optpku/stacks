# API Rationale: Lemma 15.103.3

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedLimit.tensorSingleOfIsPseudoCoherent` | The canonical total right-derived limit commutes with fixed-left tensor by a pseudo-coherent object in the exact source situation. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.piComparison_single_isIso` | Product comparison in degree-zero families is the atomic input needed by the Milnor-triangle preservation argument. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.preservesLimit_single_of_piComparison_isIso` | This criterion separates the categorical limit proof from the theorem producing product compatibility. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.preservesLimit_single_of_isPseudoCoherent` | The convenience theorem discharges product compatibility directly from pseudo-coherence. |
| `typed specialization of HomotopyLimit.IsOf.tensor_single_of_isPseudoCoherent` | The presentation-independent form works with any supplied homotopy-limit object rather than only the canonical derived-limit construction. |
| `CategoryTheory.DerivedLimit.Stage.singleTowerIso` | The stagewise evaluation tower is explicitly identified with degree-zero single embeddings. |
| `CategoryTheory.DerivedLimit.Stage.singleTowerIso_hom_app` | The forward component formula supports direct rewriting of evaluation maps. |
| `CategoryTheory.DerivedLimit.Stage.singleTowerIso_inv_app` | The inverse component formula completes two-sided calculations without unfolding the tower isomorphism. |

The canonical derived-limit theorem and presentation-independent homotopy-limit theorem coexist
because callers may already possess a different limit model.  Product preservation is split into an
input criterion and a pseudo-coherent producer, exposing the true categorical dependency.
