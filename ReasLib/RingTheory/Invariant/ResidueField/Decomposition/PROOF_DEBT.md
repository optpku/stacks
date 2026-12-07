# Proof debt: decomposition quotients and fixed-subalgebra residue fields

This manifest covers `ReasLib/RingTheory/Invariant/ResidueField/Decomposition.lean` for Stacks tag
`0BU6`.

## Concrete data audit

`fixedAlgebra`, `action`, and `residueAlgebra` are named specializations of canonical fixed-point
and residue owners.  `residueHom` is the explicit `Ideal.ResidueField.Invariant.homOfFixed`; it
does not choose representatives or inverse automorphisms.  Any reported `sorryAx` is inherited
from proposition-valued compatibility fields used to instantiate these explicit constructions.

## Proof-unit manifest

| Declaration | Canonical route | Proof status |
| --- | --- | --- |
| `Ideal.ResidueField.Invariant.Decomposition.isGaloisGroup` | `FixedPoints.quotientIsGaloisGroup` for inertia inside decomposition. | `:= sorry` |
| `Ideal.ResidueField.Invariant.Decomposition.liesOver` | `FixedPoints.under_liesOver_under_of_le`. | `:= sorry` |
| `Ideal.ResidueField.Invariant.Decomposition.smul_inertiaUnder` | The quotient-action contraction formula. | `:= sorry` |
| `Ideal.ResidueField.Invariant.Decomposition.inertia_eq_bot` | Quotient representatives and the defining kernel of the residue action. | `:= sorry` |
| `Ideal.ResidueField.Invariant.Decomposition.residueHom_bijective` | `Ideal.ResidueField.Invariant.homOfFixed_bijective`. | `:= sorry` |
| `Ideal.ResidueField.Invariant.Decomposition.isGalois` | The residue-field Galois group and `IsGaloisGroup.isGalois`. | `:= sorry` |
| `Ideal.ResidueField.Invariant.Decomposition.natCard_gal_eq_decompositionQuotient` | Cardinality transport along `residueHom_bijective`. | `:= sorry` |
