# Exterior powers under restriction of scalars: proof debt

## API classification

`exteriorPower.RestrictScalars.map` is the structure-minimal map on exterior
powers: its input map lands in a bundled canonical restriction, so its
statement has no raw-target `Module R` or scalar-tower parameters. Its
`quotient` companion starts at the indexed tensor product. The older
`restrictScalarsMap` and `restrictScalarsQuotient` are scalar-tower adapters.
`restrictScalarsQuotient_factor` records the adapter's canonical factorization through
the tensor product after changing the coefficient ring.  The companion
`restrictScalarsQuotient_factor_exteriorPower` records the other side of the
naturality square: first pass to the exterior power over the source ring, then
apply `restrictScalarsMap`.

All targets use Mathlib's `RestrictScalars` alias. New consumers should use
the namespaced bundled API; the tower adapters remain for naturally compatible
raw carriers.

## Concrete-data audit

Both maps are compositions of Mathlib universal maps and do not depend on
`sorryAx`.  They choose no basis, presentation, or module instance.

## Exact proof-unit manifest

The following theorem body in `RestrictScalars.lean` is exactly `:= sorry`:

1. `exteriorPower.restrictScalarsMap_apply_ιMulti`

This is a proposition-valued generator computation obligation.
