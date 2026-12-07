# Proof Debt: Flat tensor-product base change on derived homology

This leaf owns tag `0DJD` and reuses the canonical derived-extension homology comparison.

## API design reasons

| Owner API | Design reason |
|---|---|
| `sourceRing`, `targetRing`, `leftBaseRing`, `rightBaseRing` | Name the four tensor-product rings in the source diagram without introducing alternate ring constructions. |
| `leftFactorMap`, `rightFactorMap` | Preserve the two asymmetric factor routes into the target tensor product. |
| `productMap` | Applies the tensor-product universal property to those factor maps; it is concrete ring-hom data. |
| `leftBaseChangeMap` | Names the normalized left map whose flatness occurs in the source hypothesis. |
| `productMap_flat_of_baseChange` | Isolates the algebraic flatness bridge from the derived conclusion. The two map-induced `Algebra` structures are statement-local because they are not canonical without `bMap`. |
| `homologyComparison_isIso` | Applies the generic derived-extension homology comparison along the explicit product map and asserts its invertibility. The derived object and degree remain explicit components. |

`Module.Flat R R'` is ambient because the section assumes the fixed base-change map; the two
normalized flatness facts remain explicit arguments tied to supplied maps. No comparison morphism
or algebra instance is created by a deferred theorem.

## Proof-unit manifest

The following declarations in
`ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/Flat/BaseChange.lean` have body exactly
`:= sorry`:

- `ModuleCat.DerivedExtension.FlatBaseChange.productMap_flat_of_baseChange`;
- `ModuleCat.DerivedExtension.FlatBaseChange.homologyComparison_isIso`.

All ring abbreviations and maps are explicit data.
