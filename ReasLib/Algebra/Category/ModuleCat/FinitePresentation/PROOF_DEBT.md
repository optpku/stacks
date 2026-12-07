# Proof Debt: Finite-Presentation Cokernels

All deferred declarations are proposition-valued.  The categorical cokernel itself is Mathlib's
canonical construction; no quotient module or comparison map is selected here.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `FinitePresentation/Cokernel` | `ModuleCat.isFinitePresentation.cokernel_of_isFG`, `ModuleCat.isFinitePresentation.isClosedUnderCokernels` | Identify the categorical cokernel with the quotient by the range, use finite generation of the source to make that range finitely generated, apply the standard finite-presentation quotient theorem, and derive closure under cokernels. |
