# Mixed power-series properties: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `FieldExtension.PBasis.mixedPowerSeriesPolynomialRing.isDomain` | Makes the canonical domain fact discoverable by typeclass search for the explicit ambient ring. |
| `FieldExtension.PBasis.mixedPowerSeriesPolynomialRing.fractionRingCharP` | Propagates the coefficient characteristic to the canonical fraction field without adding a separate scalar map parameter. |
| `FieldExtension.PBasis.pthPowerMixedSubringModel.isDomain` | Supplies the domain instance needed to form each presentation fraction field. |
| `FieldExtension.PBasis.pthPowerMixedSubring.fractionSubfield_iInf_eq_frobenius` | States the source intersection directly in the common ambient subfield lattice. |
| `FieldExtension.PBasis.pthPowerMixedSubring.fractionSubfield_directed` | Exposes reverse-inclusion directedness independently of the p-basis hypothesis, since it is structural in the finite sets `J`. |
| `FieldExtension.PBasis.pthPowerMixedSubring.moduleFinite` | Keeps finiteness at the intrinsic subring level used by later completion arguments. |

All instances here are proposition-valued. The concrete rings, maps, subrings,
and subfields remain in the sibling data leaf and are not selected by these
deferred proofs.

## Exact proof-unit manifest

The following declarations in
`ReasLib/FieldTheory/PBasis/MixedPowerSeries/Properties.lean` have bodies
exactly `:= sorry`:

1. `FieldExtension.PBasis.mixedPowerSeriesPolynomialRing.isDomain`
2. `FieldExtension.PBasis.mixedPowerSeriesPolynomialRing.fractionRingCharP`
3. `FieldExtension.PBasis.pthPowerMixedSubringModel.isDomain`
4. `FieldExtension.PBasis.pthPowerMixedSubring.fractionSubfield_iInf_eq_frobenius`
5. `FieldExtension.PBasis.pthPowerMixedSubring.fractionSubfield_directed`
6. `FieldExtension.PBasis.pthPowerMixedSubring.moduleFinite`
