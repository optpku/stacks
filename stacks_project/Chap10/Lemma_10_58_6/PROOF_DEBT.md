# Lemma 10.58.6 integration memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `GradedModule.finitePiece` | `reuse_existing` | The source statement exactly matches the canonical owner, so the chapter uses a tagged recall rather than an alias theorem. |
| `GradedModule.finitePiece` | `reuse_existing` | Component finiteness is shared by Hilbert, K0, and quotient arguments; the current owner intentionally does not install a broad global instance. |
| Old homogeneous-generator and weighted-monomial helpers | `remove` | They were proof scaffolding, duplicated finite-type infrastructure, and exposed no stable downstream contract. |

## API design reasons

- The component carrier is `Submodule R M`, not `Submodule S M`: the degree-zero ring acts on a
  homogeneous piece, while a positive-degree scalar generally moves it to another piece.
- `[Module R M]`, `[Module S M]`, and `[IsScalarTower R S M]` are explicit ambient compatibility
  data; no local `letI` or `Module.restrictScalars` pin is needed because `zeroPieceModule` is the
  canonical shared instance.  The finite-piece result itself remains an explicit theorem rather
  than a global instance, avoiding a competing scalar path.
- The pointwise degree `n` is explicit and no finite generating witness is stored in the theorem.

## Deferred obligations

Only the proposition-valued proof in the ReasLib owner remains deferred.  The chapter file adds no
duplicate proof obligation.
