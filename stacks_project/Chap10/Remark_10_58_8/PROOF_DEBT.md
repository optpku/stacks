# Remark 10.58.8 integration memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `EventuallyQuasiPolynomial` | `reuse_existing` | The residue-class predicate is now a generic numerical-polynomial owner in ReasLib. |
| `K0.gradedPieceClass_eventuallyQuasiPolynomial` | `reuse_existing` | The exact mathematical statement is now recalled from the dedicated ReasLib K0/quasi-polynomial leaf. |
| Veronese/projection and affine eventual-zero helpers | `remove` | They were proof scaffolding and one route incorrectly concluded whole-function eventual vanishing. The actual theorem is retained as proposition-valued debt. |
| `K0.gradedPieceClass_of_isNoetherian` | `reuse_existing` | Noetherianity derives finite type over degree zero once in the shared data owner. |

## API design reasons

- The eventual quasi-polynomial predicate is independent of graded objects and therefore belongs under the numerical
  polynomial namespace, not in Chap10.
- The source theorem exposes only primary assumptions and the canonical class function; no chosen
  Veronese period, residue witnesses, or local instances are forced on downstream callers.
- Pieces are `Submodule R M`, matching the same model as Proposition 10.58.7 and Lemma 10.58.6.

## Deferred obligations

Only the reusable Noetherian-to-eventual-quasi-polynomial theorem retains proposition-valued proof debt;
the chapter file introduces no duplicate declaration.
