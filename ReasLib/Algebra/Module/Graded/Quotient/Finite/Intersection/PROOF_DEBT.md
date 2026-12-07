# Graded restricted quotient intersection facade memory

## Integration decisions

| Surface | Action | Reason |
| --- | --- | --- |
| Full typed `infEquivKer` check at `p := 𝒜 i` | `keep_source` | It records the canonical ambient-intersection specialization associated to Stacks `052N` without creating a second declaration. |
| Full typed `comapEquivKer` check at `p := 𝒜 i` | `keep_source` | It separately fixes the `p.comap P.subtype` carrier orientation used by the source-facing graded API, while the data remains owned by the generic quotient leaf. |
| Typed `quotientGradingRestrictScalars 𝒜 P i` check | `keep_source` | It ensures the facade still checks the actual quotient-grading family from the source instead of validating only an unrelated generic kernel fact. |
| `Submodule.Quotient.infEquivKer`, `comapEquivKer`, and companions | `reuse_existing` | The promoted generic owners have the exact semantics and a strictly smaller parameter list; the ambient owner and source presentation are connected by one explicit bridge. |
| Former `quotientGradingRestrictScalars.*` intersection wrappers | `remove` | A family/index wrapper would only rename `p := 𝒜 i`, add no mathematics, and force a grading import on non-graded consumers. |

## API design reasons

- The tagged main check spells the complete expected type of
  `Submodule.Quotient.infEquivKer (𝒜 i) P`.  Its source is the native lattice intersection, so the
  root owner matches Mathlib's submodule layer rather than either nested subtype presentation.
- The second full check records `comapEquivKer` separately.  This is not a duplicate declaration:
  it verifies that the source's `p.comap P.subtype` packaging reaches the same restricted kernel
  through the canonical ambient owner.
- `ι`, `𝒜`, and `i` appear only in the check specialization.  There is no `[DecidableEq ι]` or
  `DirectSum.Decomposition`: selecting one family value does not perform coordinate decomposition.
- The file is a discoverability facade at the graded import path.  It publicly imports only the
  actual generic mathematical owner and declares no aliases, wrappers, local notation, or
  instances.
- `ReasLib.Algebra.Module.Graded.Quotient.RestrictScalars` is a plain import: it is needed solely
  for the source-family type check, and re-exporting the whole grading implementation would widen
  the public dependency surface of the generic intersection API.
- `StacksCheckRecall` is a plain import because it supports command-level tag metadata and is not
  mathematical API that this module should re-export.
- No Noetherian or finite-dimensional specialization is added.  Consumers combine the generic
  kernel equivalence with `Submodule.Intersection.moduleFinite` only when needed.

## Import-graph handoff

- This leaf is not yet imported by `ReasLib.Algebra.Module.Graded.Quotient.Finite`.  That aggregate
  is concurrently owned by another session, so this session deliberately does not edit it.
- The safe integration step is a one-way import from that aggregate (or a narrower direct consumer)
  to this leaf.  The generic `ReasLib.LinearAlgebra.Quotient.Intersection` owner must never import
  the graded aggregate or any Chap10 module.

## Proof debt

This facade has no declarations and no proof units.  All proof debt is owned by
`ReasLib.LinearAlgebra.Quotient.Intersection` and listed in its manifest.
