# Finite graded-piece debt

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `GradedModule.finitePiece` | `promote` | The finite-piece consequence is shared infrastructure for Hilbert functions, Grothendieck classes, and quotient arguments; it must not be owned by Chap10. |
| `GradedAlgebra.finiteType_of_isNoetherian` | `promote` | Arbitrary Noetherian graded algebras need an algebra-owned finite-type bridge independent of degree-one generation and Chap10. |
| `GradedModule.zeroPieceModule` | `reuse_existing` | The module carrier and degree-zero action are supplied by the adjacent graded-module owner. |
| `Algebra.FiniteType` and `Module.Finite` | `reuse_existing` | Existing Mathlib classes already express the ambient hypotheses without a new wrapper structure. |

## API design reasons

- Pieces are `Submodule R M`, matching the standard internally graded-module model. The theorem
  relies on the canonical degree-zero action rather than strengthening the pieces to
  `Submodule S M`.
- `n` is explicit because the result is pointwise; no chosen bound or finite generating package is
  stored in the public API.
- The theorem is intentionally in `GradedModule`, not under a chapter namespace, so later Hilbert
  and associated-graded developments can import this leaf directly.
- `finitePiece` is intentionally an explicit theorem rather than a global instance: a broad
  component-finiteness instance would compete with module structures assembled through several
  scalar paths.  Data owners can derive `Module.Finite` once at their boundary when typeclass search
  needs it.
- `finiteType_of_isNoetherian` is an explicit theorem rather than a global instance.  This avoids an
  instance diamond with source-facing finite-type criteria while letting data owners derive it once.

## Deferred obligations

Only proposition-valued finite-generation and finite-type facts are deferred. No carrier, map, or
witness is hidden behind an existential placeholder.
