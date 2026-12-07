# Proof debt: Smith normal form

This manifest tracks the proposition-level laws deferred in
`ReasLib.LinearAlgebra.Matrix.SmithNormalForm`.

| Declaration | Proof route | Status |
|---|---|---|
| `Matrix.hasElementaryDivisorDiagonal_of_smithNormalDiagonal` | Use identity row and column operations and the supplied divisibility chain. | `:= sorry` |
| `isBezout_of_isElementaryDivisorDomain` | Apply diagonal reduction to a `1 × 2` row and show that invertible operations preserve its generated ideal. | `:= sorry` |
| `isElementaryDivisorDomain_of_isPrincipalIdealRing` | Diagonalize a rectangular matrix over a PID, refine its diagonal by two-entry Bezout operations, and compose the invertible transformations. | `:= sorry` |

Data audit: `Matrix.smithNormalDiagonal` is the explicit rectangular matrix
function. `Matrix.HasElementaryDivisorDiagonal` and
`IsElementaryDivisorDomain` are `Prop`-valued existence interfaces; no Smith
normal form or change-of-basis matrices are selected globally.
