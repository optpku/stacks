# Proof debt: catenarity along flat local maps

The map-level namespace is intentional: the source and target ring maps are
explicit, while localness and target properties remain typeclass hypotheses.
The three geometric consequences are split into atomic declarations.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `RingHom.Flat.Local.isNoetherianRing` | Noetherian descent along a flat local map; the explicit `hf` supports arbitrary ring homs and avoids inventing an algebra structure. | `:= sorry` |
| `RingHom.Flat.Local.equidimensional_quotient` | Prime-quotient equidimensionality, kept separate because it is useful even when source catenarity is not needed. | `:= sorry` |
| `RingHom.Flat.Local.catenarySpace` | Source catenarity consequence under the catenary/equidimensional target hypotheses. | `:= sorry` |
| `RingHom.Flat.Local.equidimensionalSpace` | Source equidimensionality companion, preserving the independent geometric conclusion. | `:= sorry` |

The local-map, Noetherian, catenary, and equidimensional assumptions remain
visible at the theorem boundary; no hidden `letI` or stronger finite-type
condition is exported.

## Proof-unit manifest

1. `RingHom.Flat.Local.isNoetherianRing` --
   `ReasLib/RingTheory/Catenary/FlatLocal.lean`.
2. `RingHom.Flat.Local.equidimensional_quotient` -- same file.
3. `RingHom.Flat.Local.catenarySpace` -- same file.
4. `RingHom.Flat.Local.equidimensionalSpace` -- same file.
