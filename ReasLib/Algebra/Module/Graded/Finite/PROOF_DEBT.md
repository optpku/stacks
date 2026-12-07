# Graded-module finiteness API memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `GradedModule.FiniteSpec` | `promote` | The pair “the graded algebra is finite type over degree zero” and “the graded module is finite over the ambient algebra” recurs independently of localization and presentation choices. |
| `GradedModule.FiniteSpec.finiteType` / `moduleFinite` | `reuse_existing` | Named projections expose the two standard Mathlib typeclasses directly, so downstream statements need not destructure an ad hoc conjunction. |
| `GradedModule.FiniteSpec.iff` | `promote` | This is the source-semantic companion required for rewriting between the bundled proposition and its two independent clauses. |

## API design reasons

- `FiniteSpec` is a `Prop` structure, not a typeclass.  The two facts are not canonical ambient
  instances determined solely by `A` and the carrier, so global inference would introduce diamonds.
- The module is the bundled `GradedModule.Left 𝒜`; its carrier, grading, and graded action therefore
  stay synchronized.  Replacing it by unrelated families of submodules would duplicate coherence
  hypotheses at each consumer.
- The degree-zero ring is inferred from `𝒜 0`.  No separate ring parameter or locally rebuilt
  `Module (𝒜 0) _` argument appears in the public predicate.
- The structure is a reusable companion predicate, not a chapter label owner or a replacement for
  `Algebra.FiniteType` and `Module.Finite`.  Consumers that need only one clause should use the
  corresponding projection.
- The explicit `_iff` theorem keeps the two-clause source meaning available without making a large
  conjunction the primary interface.

## Deferred obligations

Only `FiniteSpec.iff` is statement-stage proof debt.  The structure stores propositions and contains
no chosen generators, maps, representatives, or other non-`Prop` payload.
