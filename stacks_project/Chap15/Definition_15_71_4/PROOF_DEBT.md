# Definition 15.71.4 integration

| Recalled API | Design reason |
| --- | --- |
| `Module.IsIdealProjective` | Source predicate is an explicit ideal inclusion, deliberately not a typeclass. |
| `Module.projectiveFactorIdeal` | Strong invariant containing every scalar whose action factors through a projective module. |
| `Module.isIdealProjective_iff` | Pointwise factorisation view over elements of the chosen ideal. |
| `Module.IsIdealProjective.top_iff` | Recovers ordinary module projectivity from the top ideal. |
| `Module.projectiveFactorIdeal.eq_top_iff` | Strong ideal-valued top criterion. |

The facade defines no second ideal or predicate and has no local proof debt.
