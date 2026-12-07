# Proof Debt: Additive Extension Constructions

The concrete owners in this directory are transparent abbreviations over
Mathlib's `ObjectProperty` constructions. The remaining `sorry` terms occur
only in `Prop`-valued closure, naturality, and comparison statements.

## Interval

Finite-coproduct and bounded-shift closure:

- `additiveClosure_isClosedUnderFiniteCoproducts`
- `prop_shiftInterval_iff`
- `shiftInterval_mono_upper`
- `shiftInterval_mono_lower`

## Coproduct

Binary coproduct closure through triangles, retracts, and iteration:

- `extensionProduct_isClosedUnderBinaryCoproducts`
- `retractClosure_isClosedUnderBinaryCoproducts`
- `extensionProductIter_isClosedUnderBinaryCoproducts`

## Stage

Propagation of closure through finite additive extension stages:

- `additiveClosure_isStableUnderShift`
- `additiveExtensionStage_one`
- `additiveExtensionStageNat_monotone`
- `additiveExtensionStage_monotone`
- `additiveExtensionStageNat_isStableUnderShift`
- `additiveExtensionStage_isStableUnderShift`
- `additiveExtensionStageNat_isClosedUnderBinaryCoproducts`
- `additiveExtensionStage_isClosedUnderBinaryCoproducts`
- `mem_additiveClosure_retractClosure_of_mem`
- `additiveExtensionStageNat_le_of_le`
- `additiveExtensionStage_le_of_le`
- `additiveExtensionStageNat_succ_add`
- `additiveExtensionStage_add`

## Functor

Image comparisons under colimit-preserving, shift-commuting, or triangulated
functors:

- `map_iSup`
- `map_retractClosure_le`
- `map_shift`
- `map_shiftInterval`
- `map_objectShiftInterval`
- `map_colimitsClosure_le`
- `map_additiveClosure_le`
- `map_extensionProduct_le`
- `map_extensionProductIter_le`
- `map_additiveExtensionStageNat_le`
- `map_additiveExtensionStage_le`

## Supremum

Finite-diagram and directed-union interchange with closures and extension
products:

- `iSup_isClosedUnderColimitsOfShape_of_directed`
- `colimitsClosure_iSup_of_directed`
- `additiveClosure_iSup_of_directed`
- `iSup_isClosedUnderColimitsOfShape_of_monotone`
- `colimitsClosure_iSup_of_monotone`
- `additiveClosure_iSup_of_monotone`
- `shiftInterval_iSup`
- `retractClosure_iSup`
- `extensionProduct_iSup_left`
- `extensionProduct_iSup_right`
- `extensionProduct_iSup_of_directed`
- `extensionProduct_iSup_of_monotone`
- `extensionProductIter_iSup_of_monotone`
- `extensionProductIter_iSup_of_directed`

No non-`Prop` data owner in these leaves depends on `sorryAx`.
