# Degreewise graded-system API memory

## Integration decisions

| Declaration group | Action | Reason |
| --- | --- | --- |
| `GradedModule.degreePieceSubtype` / `degreePieceSubtype_apply` | `reuse_existing` | The independent `DegreeZero.ModuleCat` leaf owns the thin categorical inclusion; degreewise uses the raw homogeneous piece `𝒢 d` directly and defines no duplicate carrier. |
| `degreewise`, `degreewiseStageInclusion`, `degreewiseInclusion` | `promote` | The arbitrary-category diagram is the reusable owner; it packages degree-preserving maps once and keeps stage inclusions natural. |
| `degreewiseConeMap`, `degreewiseCone`, `degreewiseLimitMap` | `promote` | These form the fine-grained cone-to-limit API, with projection theorems exposing each construction without unfolding categorical data. |
| `degreewiseLimitInclusion` | `promote` | The comparison into the restricted-scalar ambient limit is a general preservation-of-limits bridge, not an adic-completion theorem. |
| `GradedModule.PNat.degreewise`, `coneMap`, `limitMap` | `keep_source` | These are thin positive-inverse-system specializations of the generic owners and remove repeated order-dual plumbing at their direct use sites. |

## API design reasons

- The generic owner is parameterized by an arbitrary category `J`; positive inverse systems are a
  specialization in the nested `PNat` namespace.  This keeps the mathematical construction reusable
  for towers, finite diagrams, and other inverse systems.
- Module pieces are `Submodule ℤ X`, i.e. additive subgroups of the ambient `A`-module.  Ordinary
  homogeneous pieces are not `A`-submodules, so changing them to `Submodule A X` would strengthen the
  mathematics incorrectly.
- The raw piece `𝒢 d` receives its `𝒜 0`-module structure from the promoted
  `GradedModule.zeroPieceModule` instance.  The categorical leaf supplies only the subtype inclusion
  into `ModuleCat.restrictScalars`, avoiding a second synthetic carrier type.
- Scalar restriction stays bundled in `ModuleCat.restrictScalars`; it is deliberately not installed
  as a global `Module (𝒜 0) X` instance.  A global owner would compete with other restriction paths
  and create instance diamonds in diagrams with several base rings.
- Degree preservation is explicit data `h𝒢`/`h𝓜` because it depends on the chosen grading and map;
  it is not a canonical typeclass property.  The corresponding functor, natural transformation, and
  cone are concrete data owners whose law fields alone are proof debt.
- Each data owner has an apply, component, or projection theorem.  Downstream proofs can therefore
  reason through stable equations instead of unfolding `ModuleCat.ofHom`, `Cone`, or `limit.lift`.
- `degreewiseLimitInclusion` asks only for preservation of the particular limit by restriction of
  scalars.  It does not impose an unrelated global completeness or adic hypothesis.
- The `PNat` abbreviations are retained at the source-facing layer because converting between
  `ℕ+`, its order dual, and categorical arrows is mechanical but noisy; the mathematical owners
  remain the generic declarations above them.

## Deferred obligations

Closure and linearity fields, functor/naturality laws, cone laws, and all apply/projection theorems are
statement-stage proof debt.  Degree pieces, functors, natural transformations, cones, and limit maps
have explicit non-`Prop` payload; no such datum is replaced by `sorry`.
