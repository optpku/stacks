# Proof Debt: Complete Weak Solutions

The module `ReasLib.RingTheory.DiscreteValuationRing.Extension.WeakSolution.Complete` is at the
STATEMENT stage.  Its proof-only imports expose the four elementary ramification steps and the
weak-solution composition API; no chapter module is imported.

| Declaration | Proof unit | Deferred content |
|---|---|---|
| `IsWeakSolutionFor.exists_of_complete` | Complete-DVR ramification induction | Pass to a localized branch of a finite normal closure, refine it into elementary inseparable and Galois steps, apply the 09EY/09F1/09F4/09F5 elimination theorems, iterate the strictly decreasing finite-level bound, compose the weak solutions, and descend to the original branch. |
| `IsWeakSolutionFor.exists_of_complete_of_extension` | Composite-extension presentation bridge | Apply the primary theorem and align the tower-derived and supplied `IsExtensionOfDiscreteValuationRings A C` instances by proof irrelevance. |

Both declarations are proposition-valued existence statements.  They do not install a canonical
solution field and do not hide any non-Prop carrier, map, or operation behind `sorry` or a public
choice definition.
