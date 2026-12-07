# Ideal-power Tor systems: API design and proof debt

This leaf applies the categorical Tor functor to the positive ideal-power
quotient system and owns the eventual-zero statement used in adic flatness.

## API design reasons

| Declaration | Reuse | Design reason | Proof/data status |
| --- | ---: | --- | --- |
| `CategoryTheory.DerivedCategory.IdealPower.torSystem` | 5/5 | Defines the tower by functor composition with the canonical positive quotient system.  An `abbrev` keeps stage and transition data definitionally connected to their existing owners. | Explicit functor data; not a proof unit. |
| `CategoryTheory.DerivedCategory.IdealPower.torSystem_obj` | 5/5 | Exposes the exact object at stage `n`, so users need not unfold two composed functors and an opposite-index convention. | `:= sorry`. |
| `CategoryTheory.DerivedCategory.IdealPower.torSystem_stepMap` | 5/5 | Exposes the successor transition induced by the quotient map; this is the computational bridge for inverse-system arguments. | `:= sorry`. |
| `CategoryTheory.DerivedCategory.IdealPower.torPowerMap_eq_zero_eventually` | 5/5 | States the source-faithful map-level Artin--Rees consequence with an explicit positive Tor degree.  The offset remains existential rather than becoming selected data. | `:= sorry`. |
| `CategoryTheory.DerivedCategory.IdealPower.torSystem_transitionMap_eq_zero_eventually` | 5/5 | Repackages the map theorem as the pro-zero property of the named tower, which is the form consumed by inverse-limit APIs. | `:= sorry`. |

The ideal, module object, and Tor degree are explicit mathematical inputs.
`Module.Finite A M` and `IsNoetherianRing A` are canonical ambient
propositions.  Positivity `0 < p` is explicit because it is a theorem premise,
not structure.  The owner stays in one universe because the selected
`ModuleCat A` and its Tor monoidal category do.

## Concrete-data audit

`torSystem` is a transparent composition of the positive ideal-power quotient
system with `Tor`; no tower is chosen by an existence theorem.  Its current
`#print axioms` output inherits `sorryAx` through proposition-valued functor
law fields in lower inverse-system owners.  The stage objects and transition
morphisms are still fixed by the displayed composition, and their intended
formulas are separately exposed by the two proposition-valued API theorems.

## Exact proof-unit manifest

The following declarations in
`ReasLib/Algebra/Homology/DerivedCategory/ModuleCat/IdealPower/Tor.lean` have
bodies exactly `:= sorry`:

1. `CategoryTheory.DerivedCategory.IdealPower.torSystem_obj`
2. `CategoryTheory.DerivedCategory.IdealPower.torSystem_stepMap`
3. `CategoryTheory.DerivedCategory.IdealPower.torPowerMap_eq_zero_eventually`
4. `CategoryTheory.DerivedCategory.IdealPower.torSystem_transitionMap_eq_zero_eventually`

`CategoryTheory.DerivedCategory.IdealPower.torSystem` is concrete functor data
and is not a proof unit.
