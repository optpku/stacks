# Proof Debt: Lattice Distance

The distance is an explicit integer expression in the two quotient lengths; no carrier or
representative is selected from an existence statement.  The definition and its algebraic laws
are split between the `Distance` and `Distance/Properties` leaves below.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Distance` | `Submodule.latticeDistance_def` | Unfold `Submodule.latticeDistance` and expose the two quotient-length terms. |
| `Distance/Properties` | `Submodule.latticeDistance_self`, `Submodule.latticeDistance_neg_swap` | Rewrite the two quotient lengths through the common intersection and use the defining integer difference. |
| `Distance/Properties` | `Submodule.latticeDistance_eq_zero_of_isField`, `Submodule.latticeDistance_add` | In the field case, every lattice is `⊤`; otherwise compare all three finite colengths through `M ⊓ M' ⊓ M''` and telescope module lengths. |
| `Distance/Properties` | `Submodule.length_difference_inf_eq_length_difference_of_le_inf` | Apply the finite-length additivity formula along the chains `N ≤ M ⊓ M' ≤ M` and `N ≤ M ⊓ M' ≤ M'`. |
