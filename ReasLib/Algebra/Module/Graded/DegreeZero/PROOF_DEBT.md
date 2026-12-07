# Degree-zero graded-piece module debt

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `GradedModule.zeroPieceModule` | `promote` | A canonical module owner for the degree-zero action on an arbitrary `R`-submodule piece; it removes repeated chapter-local `letI` blocks and preserves the standard `Submodule R M` model. |
| `GradedModule.coe_zeroPieceModule_smul` | `promote` | Small coercion/specification bridge so downstream proofs use the ambient action without unfolding the instance. |
| ambient `Module` and `SetLike.GradedSMul` laws | `reuse_existing` | The action laws come from the existing `Module S M`; only closure in the target piece is new. |

## API design reasons

- The family `ℳ` is an `R`-submodule family.  Requiring `Submodule S M` is a semantic
  strengthening and is false for ordinary graded modules, so the owner constructs the
  `𝒜 0`-module directly on the subtype.
- The instance is global and low priority: degree-zero closure is canonical once the
  graded-action instance is present, while an explicitly bundled module remains preferred.
  No local instance or chosen proof is stored in the public data.
- `AddAction.zero_vadd` is the only index transport needed; the owner therefore works for
  arbitrary acting index types and is not tied to `ℕ` acting on `ℤ`.
- The coercion theorem is intentionally separate from the instance so clients can rewrite
  actions through a stable named API rather than unfolding a reducible class value.

## Deferred obligations

The module structure has no mathematical proof debt beyond inherited typeclass laws; the
statement-stage `sorry` is confined to the specification theorem.

