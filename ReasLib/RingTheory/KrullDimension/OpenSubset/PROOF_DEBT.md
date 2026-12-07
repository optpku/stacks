# API rationale: infinite open subsets of a local spectrum

The predicate-level owner is `PrimeSpectrum.infinite_coe_of_ne_bot_of_not_krullDimLE_one`; the
numeric theorem `PrimeSpectrum.infinite_coe_of_ne_bot_of_two_le_ringKrullDim` is its source-facing
companion.

| Choice | Reason |
|---|---|
| `PrimeSpectrum` namespace | The conclusion concerns points of `Spec(R)`, not a property of a particular Chapter 10 construction.  The namespace keeps the declaration discoverable beside `basicOpen` and spectrum order/topology APIs. |
| `U : TopologicalSpace.Opens (PrimeSpectrum R)` | A bundled open is the Mathlib object used by downstream lattice/topology code.  It avoids a second public predicate taking `IsOpen U`. |
| `hU : U ≠ ⊥` | Nonemptiness is expressed in the open lattice and can be converted by `U.ne_bot_iff_nonempty`; callers do not need a separate `Set.Nonempty` wrapper. |
| `Set.Infinite (U : Set (PrimeSpectrum R))` | The source conclusion is about points, so the coercion is exposed only at the conclusion where it carries mathematical meaning. |
| predicate and numeric companions | `Ring.KrullDimLE 1 R` is the Mathlib-level dimension predicate, while `2 ≤ ringKrullDim R` is the concise interface used by the source and common dimension arguments. |
| `[IsDomain R] [IsLocalRing R] [IsNoetherianRing R]` | These are the actual hypotheses of the generic-point/finite-open argument.  No artificial `Nonempty`, `Finite`, or proof-local instances are part of the API. |

The chapter's former long theorem name is a source-facing compatibility bridge.  The owner has no
dependency on Chapter 10 and is intentionally not added to a concurrently edited aggregate file;
downstream code can import this leaf directly.
