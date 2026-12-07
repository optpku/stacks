# Proof debt: principal-power lengths in dimension one

This manifest tracks the two proposition-level proofs deferred in
`ReasLib.RingTheory.LocalRing.DimensionOne.OrderOfVanishing`.

| Declaration | Proof route | Status |
|---|---|---|
| `IsLocalRing.DimensionOne.principalPowerLength_le` | Rewrite principal-ideal powers and quotient lengths through `Ring.ord`, then apply `Ring.ord_pow_le`. | `:= sorry` |
| `IsLocalRing.DimensionOne.principalPowerLength_eq_of_mem_nonZeroDivisors` | Perform the same rewrites and apply the exact nonzerodivisor formula `Ring.ord_pow`. | `:= sorry` |
