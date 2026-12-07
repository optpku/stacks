# Proof Debt: Purely Inseparable Ramification Elimination

This leaf owns the two source interfaces for tag `09EY`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `IsWeakSolutionFor.ramificationElimination` | Split the upper ramification index into `1` or `p`; compose the weakly-unramified tower in the first case, and in the second split the uniformizer equation into the radical-generator branch or the 09EW/09EX normalized base-change `SourceTower` branch. | `:= sorry` proposition |
| `IsWeakSolutionFor.ramificationElimination_of_extension` | Apply the main theorem and align the supplied composite DVR-extension instance with `of_tower A B C` by proof irrelevance. | `:= sorry` proposition |

## Data audit

Both declarations are proposition-valued disjunctions.  The third alternative is a genuine source
existence statement, and its concrete tensor products, integral closures, maps, and adjacent DVR
extensions are already explicit fields of `DVR.BaseChange.SourceTower`; this leaf does not choose
or replace them with `sorry`-backed data.  `#print axioms DVR.BaseChange.SourceTower` and
`#print axioms ramificationElimination` expose the distinction at the bottom of the Lean file.
