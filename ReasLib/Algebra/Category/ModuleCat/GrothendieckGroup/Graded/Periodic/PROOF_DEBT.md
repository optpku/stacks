# Eventually quasi-polynomial graded K0 debt

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `K0.gradedPieceClass_eventuallyQuasiPolynomial` | `promote` | The Veronese/quasi-polynomial conclusion is reusable outside the source remark. |
| `K0.gradedPieceClass_of_isNoetherian` | `reuse_existing` | The data owner already derives finite type without a forced theorem parameter. |
| `EventuallyQuasiPolynomial` | `reuse_existing` | The numerical predicate is independent of K0 and remains in its own leaf. |

## API design reasons

- This theorem is in a dedicated `Graded.Periodic` leaf so importing basic K0 graded classes does not
  pull in eventual quasi-polynomial infrastructure.
- Its parameters are only the mathematically primary graded algebra/module data and Noetherian and
  finite-module classes; no Veronese witness is exposed.
- The theorem is named inside `CategoryTheory.ModuleCat.K0`, keeping the public name short and
  avoiding a chapter-number namespace.

## Deferred obligations

The Veronese proof is proposition-valued debt.  The class function and its finite component data are
provided by the imported canonical owners.
