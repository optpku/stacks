# Proof Debt: Visible Closed-Point Fibers

The induced forms, invisible subspace, visible quotient, inclusion, quotient map, short complex,
visible classes, and selected-sections map are explicit data. Deferred claims are computation,
exactness, surjectivity, and the localized splitting criterion.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `ClosedPointFiber/Visible` | `Module.ClosedFiber.smulTop_le_ker_quotientLinearFormBase` | Show ideal multiples vanish under the quotient-valued form. |
| `ClosedPointFiber/Visible` | `Module.ClosedFiber.quotientLinearFormMap_map_smul` | Verify compatibility of the lifted quotient map with `R / x` scalars. |
| `ClosedPointFiber/Visible` | `Module.ClosedFiber.linearForm_map_add` | Transport additivity through the quotient/residue-field equivalence. |
| `ClosedPointFiber/Visible` | `Module.ClosedFiber.linearForm_map_smul` | Transport scalar compatibility through the quotient/residue-field equivalence. |
| `ClosedPointFiber/Visible` | `Module.ClosedFiber.quotientMap_comp_inclusion` | Compute that the quotient map kills the invisible subspace. |
| `ClosedPointFiber/Visible` | `Module.ClosedFiber.shortExact` | Establish short exactness of the subtype inclusion followed by the quotient map. |
| `ClosedPointFiber/Visible` | `Module.ClosedFiber.visibleClass_surjective` | Compose the two canonical quotient surjections. |
| `ClosedPointFiber/Visible` | `Module.ClosedFiber.invisible_le_ker_linearForm` | Use membership of each induced form in the defining span of the dual coannihilator. |
| `ClosedPointFiber/Visible` | `Module.ClosedFiber.visibleLinearForm_apply_visibleClass` | Evaluate the induced quotient form on a global section class. |
| `ClosedPointFiber/Visible` | `Module.ClosedFiber.visibleLinearForm_surjective` | Identify the visible dual with the span of fiber forms and lift forms using finite presentation. |
| `ClosedPointFiber/Visible` | `Module.ClosedFiber.selectedSectionsSplitAfterInverting_iff_linearIndependent` | Compare a localized left inverse with coordinate forms on the visible fiber in both directions. |

## Data audit

Every non-Prop declaration is assembled from `LinearMap.comp`, `Submodule.liftQ`, transported
scalars, `Submodule.dualCoannihilator`, subtype/mkQ maps, or `Pi.basisFun.constr`. Any inherited
`sorryAx` lies in the listed law fields or propositions, not in a separately chosen carrier or map.
