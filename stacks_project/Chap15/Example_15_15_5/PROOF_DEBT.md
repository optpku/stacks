# Example 15.15.5 API rationale

This file is a tagged recall of the square-zero shift example in
`ReasLib/RingTheory/MvPolynomial/SquareZero/Shift.lean`; it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `MvPolynomial.SquareZero.Shift.Ring` | Names the coefficient ring once, so the shift map, residue comparison, and cokernel all share a stable ambient type instead of repeating the quotient construction. |
| `MvPolynomial.SquareZero.Shift.map` | Exposes the displayed shift linear map as concrete data independently of any unproved property of it. |
| `MvPolynomial.SquareZero.Shift.ring_isAutoAssociated` | Isolates the ring-side hypothesis needed to place the counterexample in the exact source class. |
| `MvPolynomial.SquareZero.Shift.injective` | Records ordinary injectivity separately because it is weaker than universal injectivity and is reused by cokernel arguments. |
| `MvPolynomial.SquareZero.Shift.universallyInjective` | States stability under arbitrary scalar extension on the already named map, avoiding repeated tensor-map reconstruction. |
| `MvPolynomial.SquareZero.Shift.quotientMapByMaximalIdeal_bijective` | Captures the residue-level isomorphism as bijectivity of the canonical induced map without choosing inverse data. |
| `MvPolynomial.SquareZero.Shift.not_surjective` | Separates failure of surjectivity from stronger nonsplitting and cokernel properties, preserving the precise clause of the example. |
| `MvPolynomial.SquareZero.Shift.not_split` | Records that no linear retraction exists, the property directly contrasting universal injectivity with split injectivity. |
| `MvPolynomial.SquareZero.Shift.Cokernel` | Names the canonical quotient by the shift range as data, giving all later module properties one common target. |
| `MvPolynomial.SquareZero.Shift.cokernel_flat` | States flatness independently so callers do not need the stronger generation or nonprojectivity conclusions. |
| `MvPolynomial.SquareZero.Shift.cokernel_countablyGenerated` | Exposes the exact size bound of the constructed cokernel rather than folding it into the counterexample conjunction. |
| `MvPolynomial.SquareZero.Shift.cokernel_not_projective` | Records the first obstruction to splitting as a direct property of the named cokernel. |
| `MvPolynomial.SquareZero.Shift.cokernel_not_mittagLeffler` | Isolates the stronger negative property that makes the example useful beyond nonprojectivity. |

The ring, map, and cokernel are concrete data audited in the ReasLib owner; every mathematical
claim about them is a separate Prop theorem. No unproved theorem is used to select data.
