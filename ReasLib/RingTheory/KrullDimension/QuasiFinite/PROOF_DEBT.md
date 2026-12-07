# Proof Debt: Krull Dimension of Quasi-Finite Maps

This leaf separates pointwise quasi-finite dimension bounds from the
construction of fibers and localizations, which remain in their canonical
owners.

## API design

| Declaration | Role and design reason | Assumption boundary |
| --- | --- | --- |
| `Algebra.QuasiFiniteAt.height_le_under_height` | States the local invariant first: at a selected target prime, quasi-finiteness bounds its height by the height of its contraction. The `Algebra.QuasiFiniteAt` namespace absorbs the pointwise property. | Requires only commutative rings, an algebra structure, and `[Algebra.QuasiFiniteAt R q.asIdeal]`; finite type is not added to this primitive. |
| `Algebra.QuasiFiniteAt.ringKrullDim_localizationAtPrime_le` | Converts the height comparison into the reusable local-ring Krull-dimension inequality. | Adds `[Algebra.FiniteType R S]`, exactly where the local dimension comparison needs it, while keeping the prime ideal explicit. |
| `Algebra.QuasiFinite.ringKrullDim_fiberLocalRingAt_eq_zero` | Gives the global quasi-finite consequence directly for the canonical local fiber at a target point. This avoids requiring callers to choose or unfold a fiber presentation. | Uses `[Algebra.QuasiFinite R S]`; the target point remains explicit and no Noetherian assumption is imposed. |

The height theorem, local-ring theorem, and fiber theorem are independent API
surfaces rather than a conjunction: consumers can use the weakest applicable
assumptions and do not need to unpack unrelated conclusions.

## Proof-unit manifest

All theorem bodies below are statement-stage proof debt and are exactly
`:= sorry` in `ReasLib/RingTheory/KrullDimension/QuasiFinite.lean`.

1. `Algebra.QuasiFiniteAt.height_le_under_height`
2. `Algebra.QuasiFiniteAt.ringKrullDim_localizationAtPrime_le`
3. `Algebra.QuasiFinite.ringKrullDim_fiberLocalRingAt_eq_zero`
