# Quasi-regular quotient deformation: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingTheory.Sequence.IsQuasiRegularSequence.flatQuotient_of_locallyNilpotent` | States flatness deformation directly for the canonical quotient by `Ideal.ofList f`. The quasi-regularity hypothesis lives on the reduced family modulo the extended base ideal, while locally nilpotentness remains an explicit property of that ideal. |
| `RingTheory.Sequence.IsQuasiRegularSequence.smoothQuotient_of_locallyNilpotent` | Gives the smooth analogue independently: the ambient map retains flatness and finite presentation, and smoothness of the closed-fiber quotient is a canonical instance hypothesis. |

The list is finite data already, so no separate `Fintype` or finite-generation
assumption is exposed. Quotient rings, mapped ideals, and quotient maps are
canonical; the owner introduces no local algebra structures or selected prime
neighborhoods in its public surface.

## Exact proof-unit manifest

Both declarations in
`ReasLib/RingTheory/Sequence/QuasiRegular/Deformation.lean` have bodies exactly
`:= sorry`:

1. `RingTheory.Sequence.IsQuasiRegularSequence.flatQuotient_of_locallyNilpotent`
2. `RingTheory.Sequence.IsQuasiRegularSequence.smoothQuotient_of_locallyNilpotent`
