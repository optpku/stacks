# Proof debt: J-0 transfer for finite type domains

## API design

| Declaration | API reason |
|---|---|
| `IsJ0Ring.FiniteTypeDomain.descend` | Packages descent along an injective finite type map of domains.  The namespace groups it with the reverse transfer direction without inventing a new structure or map owner. |
| `IsJ0Ring.FiniteTypeDomain.ascend` | Packages generic separable ascent.  Separability is expressed by `FractionRing.isSeparableOf h_injective`, which fixes the induced fraction-field algebra without installing a global algebra instance or choosing a fraction-field equivalence. |

Injectivity and separability remain explicit propositions because they are properties of this map,
not canonical typeclass facts.  The descent theorem keeps `IsNoetherianRing R`, while the ascent
theorem obtains Noetherianity of `R` from `IsJ0Ring R`; no redundant Noetherian assumption is added.
Both conclusions are proposition-valued and select no localization or fraction-field data.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `IsJ0Ring.FiniteTypeDomain.descend` | `ReasLib/RingTheory/Regular/JRing/FiniteTypeDomain.lean` | Descend a nonempty regular basic open from the finite type target to the source using injectivity and generic localization. |
| `IsJ0Ring.FiniteTypeDomain.ascend` | `ReasLib/RingTheory/Regular/JRing/FiniteTypeDomain.lean` | Use separability of the induced fraction-field extension to obtain a generically regular localization of the target. |

