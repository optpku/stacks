# API integration rationale: Chap10 10.69.0.1

| Chapter surface | Canonical owner | Design reason |
| --- | --- | --- |
| Internal quotient carrier and comparison maps | `RingTheory.Sequence.QuasiRegular.internalPiece` / `internal` / `internalPieceEquiv` / `internalAddEquiv` | Chapter infrastructure now uses the ReasLib names directly. The canonical `Ideal.AssociatedGraded.piece` and `gradedModule` remain the preferred public targets. |
| `quasiRegularAssociatedGradedMonomialWeight` | `QuasiRegular.monomialWeight` | The chapter keeps a reducible product spelling for representative computations and exposes an equality bridge; reusable statements use the short ReasLib owner. |
| `quasiRegularAssociatedGradedPolynomialSmul` | `QuasiRegular.internalPolynomialSmul` | The internal action is transported from the canonical associated-graded action.  The chapter no longer owns a second coefficientwise finite sum. |
| `quasiRegularSequenceAssociatedGradedSourceComm` | `QuasiRegular.comparisonSourceComm` | The tensor swap is a canonical linear map.  Sharing its module instances avoids the former anonymous `let`-bound reconstructions and keeps the chapter map definitionally equal to downstream source maps. |
| `quasiRegularSequenceAssociatedGradedMapAux` | `QuasiRegular.baseChangeMap` plus `QuasiRegular.internalLinearEquiv` | Both the base-change lift and presentation change are ReasLib owners; the chapter declaration is only their source-facing composition. |
| Internal scalar compatibility and linear equivalence | `QuasiRegular.internalAddEquiv_map_smul` / `internalLinearEquiv` | Chapter infrastructure uses the owner directly, so scalar compatibility and the transferred instance boundary are recorded only once in ReasLib. |

## Direct proof debt

There are exactly **14** direct `sorry` proof units in this support subtree. Every unit below proves
a proposition; all linear maps, quotient objects, scalar actions, and equivalences have explicit
data with no direct hole.

### `AssociatedGradedBasic.lean` (1)

- `quasiRegularStage_zero_mem`

### `QuasiRegularMonomialAction.lean` (10)

- `quasiRegularAssociatedGradedMonomialWeight_eq_monomialWeight`
- `quasiRegularAssociatedGradedMonomialWeight_add`
- `quasiRegularAssociatedGradedMonomialMapToPiece_ker_le`
- `quasiRegularAssociatedGradedMonomialMapOnPiece_zero`
- `quasiRegularAssociatedGradedMonomialMapOnPiece_add`
- `quasiRegularAssociatedGradedMonomialAction_zero`
- `quasiRegularAssociatedGradedPolynomialSmul_monomial`
- `quasiRegularAssociatedGradedPolynomialSmul_add`
- `quasiRegularAssociatedGradedInternal_zero_smul`
- `quasiRegularAssociatedGradedInternal_smul_zero`

### `QuasiRegularSourceBridge.lean` (3)

- `quasiRegularAssociatedGradedDegreeZeroInclusion_map_smul`
- `quasiRegularAssociatedGradedMonomialMapOnPiece_zero_class_aux`
- `quasiRegularSequenceAssociatedGradedMapAux_tmul_monomial`

## Proof strategy

The monomial-action support files still expose the internal presentation used by older chapter
proofs.  Proofs that depended on unfolding an opaque canonical owner were replaced by `:= sorry` at
the statement stage; their declarations and all non-Prop map data remain explicit.  Future proof
work should proceed through the ReasLib `QuasiRegular` API rather than restoring implementation-level
unfolding of chapter aliases.
