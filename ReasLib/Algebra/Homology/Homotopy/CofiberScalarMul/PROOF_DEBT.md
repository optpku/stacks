# Scalar-product homotopy cofibers: API design and proof debt

## API design reason

`ChainComplex.homotopyCofiber.exists_homotopyEquiv_smul_mul` is deliberately
existential.  The connecting map between the shifted `f`-cofiber and the
`g`-cofiber is not canonical, and downstream arguments use only existence of
a homotopy equivalence.  Keeping both the map and equivalence under `Exists`
and `Nonempty` avoids exporting arbitrary coordinate data.  The theorem is
stated for an arbitrary chain complex of modules, so the Koszul specialization
can reuse it without duplicating the homological argument.

The complex and scalars are explicit mathematical inputs.  No finiteness,
Noetherianity, or boundedness hypothesis is introduced.

## Exact proof-unit manifest

The following declaration in
`ReasLib/Algebra/Homology/Homotopy/CofiberScalarMul.lean` has body exactly
`:= sorry`:

1. `ChainComplex.homotopyCofiber.exists_homotopyEquiv_smul_mul`

This leaf introduces no non-Prop data.
