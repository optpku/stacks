# Homogeneous quotient-pieces integration memory

## Integration decisions

| Former surface | Action | Reason |
| --- | --- | --- |
| `DirectSum.Decomposition.quotientComponentMap` | `reuse_existing` | The component linear map is already a generic ReasLib owner. |
| `DirectSum.Decomposition.quotientDecompose` / `quotientDecomposition` | `reuse_existing` | Quotient decomposition and inverse laws are shared infrastructure, independent of Chap10. |
| `DirectSum.Decomposition.quotientRestrictScalars` | `reuse_existing` | Larger-scalar quotient presentations are handled by the dedicated transport owner. |
| `Submodule.mapGradedSMul` | `reuse_existing` | Scalar-compatible image gradings have a generic membership/instance API. |
| Old component-finiteness and K0 short-exact wrappers | `remove` | Component finiteness is supplied by `GradedModule.finitePiece`; the short-exact core can use the generic `ObjectProperty.GrothendieckGroup.of_shortExact`, while the degreewise/A₀ carrier bridge still belongs in a separate owner.  The old wrappers also used the wrong `Submodule S M` carrier. |

## API design reasons

- This file is a recall-only support surface, so downstream code can import the smallest canonical
  ReasLib leaf without depending on a chapter proof script.
- No local `AddAction`, `Module`, or `Module.Finite` instances are rebuilt; the shared owners encode
  the degree-zero action and quotient transport once.
- The recall tag is attached to the component-map owner so the source-facing file remains searchable
  without making this chapter namespace a second declaration owner.

## Deferred obligations

No declarations are introduced here.  Any quotient proof debt belongs to the imported ReasLib owners.
