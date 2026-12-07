# Proof debt: finite modules over Bezout domains

This manifest tracks the structural module results deferred in
`ReasLib.Algebra.Module.Bezout`.

| Declaration | Proof route | Status |
|---|---|---|
| `Module.IsTorsionFree.freeOfFiniteOfIsBezout` | Induct on a finite generating family, splitting a principal coefficient ideal and its torsion-free kernel. | `:= sorry` |
| `Submodule.freeOfFiniteOfIsBezout` | Move the finite submodule into a finite free coordinate summand and induct by splitting the last-coordinate principal image. | `:= sorry` |
| `Module.Finite.torsionQuotientFree` | Apply the finite torsion-free module theorem to the canonical quotient by torsion. | `:= sorry` |
| `Module.Finite.torsionSplit` | Split the quotient map using projectivity of the free quotient and identify its kernel with the torsion submodule. | `:= sorry` |
| `Module.Finite.torsion` | Transport finite generation to the torsion factor through the preceding splitting. | `:= sorry` |
| `Module.FinitePresentation.torsionQuotientFree` | Derive finiteness from finite presentation and invoke the finite-module theorem. | `:= sorry` |
| `Module.FinitePresentation.torsionSplit` | Derive finiteness from finite presentation and invoke the finite-module splitting. | `:= sorry` |
| `Module.FinitePresentation.existsTorsionCyclicRetract` | Apply 0ASQ to the torsion submodule and remove zero-generator coordinates, whose maps into torsion vanish. | `:= sorry` |

The quotient and torsion submodule are canonical Mathlib objects. Splittings
and cyclic presentations remain existential because their complements,
generators, and retractions are noncanonical.
