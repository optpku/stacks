# Proof debt: ideal-power quotient resolutions

The concrete quotient cover, its source, and its morphism are owned explicitly by
`ModuleCat.IdealPower.Cover`. This leaf adds one existence theorem for the iterated
resolution and no new chosen public datum.

Exactly this theorem body is `:= sorry`:

1. `ChainComplex.IdealPowerResolution.exists_resolution`

The existential complex and augmentation match the mathematical existence statement; clients
use `IsTermwiseQuotientSum` rather than inspecting any proof-stage construction.
