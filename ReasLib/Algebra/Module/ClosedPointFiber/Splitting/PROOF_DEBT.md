# Proof Debt: Splitting from Closed-Point Fibers

The dependence locus and codimension predicate are transparent propositions.
`CodimControlledExtension` exposes the chosen section, exceptional locus, and all three source
conditions as fields; its existence theorem remains genuinely noncanonical.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `ClosedPointFiber/Splitting` | `Module.ClosedFiber.existsSectionWithPrescribedVisibleClasses` | Combine visible-class lifts with module Chinese remainder for finitely many distinct maximal ideals. |
| `ClosedPointFiber/Splitting` | `Module.ClosedFiber.existsSectionWithCodimControlledDependenceLocus` | Avoid all low-codimension dependence components while interpolating prescribed visible classes. |
| `ClosedPointFiber/Splitting` | `Module.ClosedFiber.hasLocalFreeSummandRankGT_iff_finrank_visible` | Identify local free-summand rank with visible-fiber dimension for a finite presentation. |
| `ClosedPointFiber/Splitting` | `Module.ClosedFiber.existsLinearEquivProdOfLocalFreeSummandRankGT` | Construct a globally unimodular section by codimension control and split off its rank-one summand. |
| `ClosedPointFiber/Splitting` | `Module.ClosedFiber.existsLinearEquivProdOfFinrankVisibleGTDimension` | Translate the visible dimension hypothesis through the local criterion and apply the splitting theorem. |

## Data audit

`CodimControlledExtension` has explicit witness and law fields. `HasFreeSummandRankGT` and
`HasLocalFreeSummandRankGT` are propositions; all complements and linear equivalences remain under
the source-genuine `Exists`/`Nonempty` conclusions rather than becoming global choices.
