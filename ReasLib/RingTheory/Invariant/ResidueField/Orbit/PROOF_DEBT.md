# Invariant residue-field orbit proof debt

This leaf owns residue-field transport along one invariant orbit for Stacks tag `09ED`.

## Concrete data audit

`Ideal.ResidueField.Invariant.algEquivOfSmulEq` is the explicit fraction-field extension of the
quotient algebra equivalence induced by the acting element. Its carrier and maps are concrete;
an axiom audit may report `sorryAx` only through the proposition-valued ideal-map equality used
to justify the quotient equivalence.

## Proof unit manifest

| Declaration | Proof body | Status |
| --- | --- | --- |
| `Ideal.ResidueField.Invariant.comap_eq_of_smul_eq` | `:= sorry` | pending |
| `Ideal.ResidueField.Invariant.map_eq_of_smul_eq` | `:= sorry` | pending |
| `Ideal.ResidueField.Invariant.isSeparable_iff_of_smul_eq` | `:= sorry` | pending |

The first two units are the map/comap forms of pointwise ideal transport by an algebra
equivalence. The last transports separability through the explicit `algEquivOfSmulEq`.
