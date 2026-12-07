# Module-category degree-zero piece API memory

## Integration decisions

| Declaration group | Action | Reason |
| --- | --- | --- |
| `GradedModule.degreePieceSubtype` / `degreePieceSubtype_apply` | `promote` | The canonical `ModuleCat` inclusion and its evaluation equation are the fine-grained maps consumed by naturality and limit APIs. |
| `ModuleCat.restrictScalars` | `reuse_existing` | Mathlib already owns the categorical scalar restriction; this leaf only places the homogeneous carrier inside it. |

## API design reasons

- The carrier is `Submodule ℤ X`, not `Submodule A X`: an integer-graded homogeneous piece is an
  additive subgroup, while the degree-zero algebra acts only after restriction of scalars.
- The raw piece `𝓧 d` is already a `Submodule ℤ X`; its `𝒜 0`-module structure comes from the
  promoted `GradedModule.zeroPieceModule` instance.  This avoids a duplicate synthetic
  `Submodule (𝒜 0)` carrier and keeps coercions definitionally transparent.
- The inclusion is exposed as a `ModuleCat` morphism rather than a bare linear map, so it composes
  directly with diagram maps, cones, and limit projections.
- The leaf imports `GradedNatInt` itself because the public `ℕ`-to-`ℤ` graded action is part of its
  typeclass boundary; users should not have to import `Degreewise` merely to make `VAdd ℕ ℤ` resolve.
- The apply and membership lemmas are separate from the data definitions.  Downstream proofs can
  use stable equations and avoid unfolding `ModuleCat.ofHom` or coercions.
- This leaf is the single owner of the categorical inclusion.  `Degreewise.lean` imports it and only
  owns diagrams/cones/limits; duplicate carrier and inclusion declarations there were removed to
  keep imports acyclic and make the API reusable outside inverse systems.

## Deferred obligations

Linearity and the small apply fact are proposition-valued statement-stage debt.  The subtype carrier
and categorical morphism are explicit concrete data; no new carrier witness is hidden.
