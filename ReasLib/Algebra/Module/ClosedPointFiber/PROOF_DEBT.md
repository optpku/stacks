# Proof Debt: Module Fibers at Closed Points

`ClosedPointFiber`, its residue-field action, `tensorEquiv`, and the section map are explicit
quotient, transported-action, linear-equivalence, and quotient-map data. The only deferred units
are canonical class facts and finite-dimensionality propositions.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Algebra/Module/ClosedPointFiber` | `Module.ClosedFiber.isMaximal` | Read maximality from the closed-singleton witness carried by a closed point of `Spec(R)`. |
| `Algebra/Module/ClosedPointFiber` | `Module.ClosedFiber.instIsScalarTower` | Verify compatibility of the original and residue-field scalar actions after transport through `R / x ≃ₐ[R] κ(x)`. |
| `Algebra/Module/ClosedPointFiber` | `Module.ClosedFiber.finiteDimensional_of_finite` | Transport finite-dimensionality of `κ(x) ⊗[R] N` through `tensorEquiv`. |
| `Algebra/Module/ClosedPointFiber` | `Module.ClosedFiber.finiteDimensional_of_finitePresentation` | Reduce finite presentation to module finiteness and apply the finite-fiber theorem. |

## Data audit

- `residueFieldAlgEquiv` delegates to the canonical quotient/residue-field equivalence.
- `instModule` transports the standard quotient action; no action is selected by a theorem.
- `tensorEquiv` is the explicit composite of tensor congruence and
  `TensorProduct.quotTensorEquivQuotSMul`.
- Their current axiom prints may inherit `sorryAx` through the proposition-valued maximality
  instance `isMaximal`; no carrier, action formula, or equivalence map is supplied by that proof.
