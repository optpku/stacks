# Proof Debt: Retract-Stable Object Properties

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `ObjectProperty/Retract/InverseImage` | `IsStableUnderRetracts.inverseImage` | Map a retract diagram through the functor and apply retract stability of the target object property. |
| `ObjectProperty/Retract/Lattice` | `IsStableUnderRetracts.inf`, `sup`, `iInf`, `iSup` | Unpack the pointwise conjunction, disjunction, universal quantifier, or existential quantifier and apply retract stability in the selected component. |

All instances are proposition-valued and introduce no chosen retract, object, or morphism data.
