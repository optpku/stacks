# Proof debt: minimal-prime localizations in dimension one

This manifest tracks the computation laws and proposition-level theorems
deferred in `ReasLib.RingTheory.LocalRing.DimensionOne.MinimalPrime`.

| Declaration | Proof route | Status |
|---|---|---|
| `IsLocalRing.DimensionOne.MinimalPrime.eval_apply` | Unfold the product evaluation ring hom and reduce to function application. | `:= sorry` |
| `IsLocalRing.DimensionOne.MinimalPrime.eval_comp_algebraMap` | Ext a base element and compare the coordinate of the product algebra map with the localization map. | `:= sorry` |
| `IsLocalRing.DimensionOne.MinimalPrime.mem_intersection_iff` | Rewrite membership in the infimum of the range of all minimal primes. | `:= sorry` |
| `IsLocalRing.DimensionOne.MinimalPrime.exists_pow_eq_of_equal_localizations` | Kill the reduced-diagonal kernel by a maximal-ideal power and factor the difference of powers. | `:= sorry` |
| `IsLocalRing.DimensionOne.MinimalPrime.exists_pow_mem_range_of_maximalIdeal_add_intersection` | Use maximal-ideal-power torsion of the reduced diagonal cokernel and expand a sufficiently high power. | `:= sorry` |
| `IsLocalRing.DimensionOne.MinimalPrime.exists_sameImage_integralSourceElem` | Apply integral lying-over to the coordinate primes and choose a diagonal image element avoiding every minimal prime. | `:= sorry` |
| `IsLocalRing.DimensionOne.MinimalPrime.encard_le_ord` | Compare reduced-diagonal quotient lengths over all minimal-prime coordinates and cancel the asymptotic power exponent. | `:= sorry` |

Data audit: `localizations` is the explicit dependent product, `eval` is
`Pi.evalRingHom`, and `intersection` is the explicit infimum of the minimal
prime family. Their computational content is independent of `sorryAx`; only the
listed proposition-valued laws and theorems are deferred.
