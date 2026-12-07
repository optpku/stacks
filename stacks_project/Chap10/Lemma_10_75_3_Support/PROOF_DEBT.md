# Lemma 10.75.3 proof debt

This manifest lists all 18 direct `sorry` tokens in `Lemma_10_75_3.lean` and
its support tree; they are exactly 18 proposition-valued proof units. The only hole
inside a data declaration is `rowAugmentation.comm'`: the chain-map components
are explicit, and the placeholder proves only their commutativity equation.
No concrete object, morphism, equivalence, operation, or witness is selected
by `sorry`.

## Main statement (4)

- `totalToColumnCokernel_comm`
- `totalToColumnCokernel_eq_flip`
- `totalToColumnCokernel_quasiIso`
- `resolved_double_complex_homology_comparison_naturality`

## Support/Base (8)

- `rowAugmentation.comm'`
- `rowCokernelMapComponent_comm_chain`
- `totalToRowCokernel_naturality` (private)
- `rowAugmentation_comp_zero` (private)
- `rowAugmentation_exactAndEpi_zero` (private)
- `rowCokernelProjection_refinement`
- `rowZeroBoundary_refinement`
- `rowPositiveBoundary_refinement`

## Support/Core (5)

- `totalAntidiagonalProjection_sigmaπ` (private)
- `totalAntidiagonalProjection_ext`
- `singleVerticalDifferential_projection` (private)
- `rawZigzagSignCoefficient` (private)
- `boundaryRawProjectionCoefficient`

## Support/RowBoundary (1)

- `totalToRowCokernel_quasiIso`

## Support/RowCycle (0)

`RowCycle.lean` contains no direct `sorry`.
