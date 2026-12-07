# Proof Debt: Epp Weak-Solution Existence

The module `ReasLib.RingTheory.DiscreteValuationRing.Extension.WeakSolution.Epp` is at the
STATEMENT stage.  Its single theorem is proposition-valued and depends only on reusable ReasLib
owners; no chapter module is imported.

| Declaration | Proof unit | Deferred content |
|---|---|---|
| `IsWeakSolutionFor.exists_of_epp` | Epp reduction | Handle residue characteristic zero by the uniformizer-root/Abhyankar construction.  In positive characteristic, pass to the ramification-elimination square, transport the stable power intersection through the separable-closure residue square, use Cohen/completion structures, apply `exists_of_complete`, and descend the resulting weak solution. |

The existential solution field is part of the theorem's mathematical conclusion.  No canonical
field, algebra map, scalar tower, or other non-Prop datum is selected by a public definition.
