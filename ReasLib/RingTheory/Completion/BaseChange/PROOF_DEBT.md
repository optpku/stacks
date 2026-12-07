# Completed base change: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `AdicCompletion.BaseChange.ideal` | Names the image of the new base's maximal ideal under the canonical right tensor inclusion. |
| `AdicCompletion.BaseChange.ring` | Names completion of the tensor product along that ideal without introducing a second carrier. |
| `AdicCompletion.BaseChange.toTarget` | Owns the explicit tensor-product map induced by the compatible `C -> B` and `A' -> B` maps. |
| `AdicCompletion.BaseChange.toTarget_adicContinuous` | Separates the continuity certificate needed by the completion universal property. |
| `AdicCompletion.BaseChange.map` | Owns the canonical extension from completed base change to the complete target. |
| `AdicCompletion.BaseChange.map_comp_algebraMap` | Specifies the extension on the dense pre-completion tensor product. |
| `AdicCompletion.BaseChange.existsFormallySmoothLift` | Combines the complete-local lift with surjectivity of completed base change. |
| `AdicCompletion.BaseChange.toTargetSurjectiveOfBaseSurjective` | Isolates the surjective-base consequence for the uncompleted map `C -> B`. |
| `AdicCompletion.BaseChange.targetFiniteOfBaseFinite` | Isolates finite-module descent when the base change is finite. |
| `AdicCompletion.BaseChange.mapBijectiveOfFlat` | Expresses the flat case as bijectivity of the explicit canonical map. |

`ideal` and `ring` are abbreviations over canonical Mathlib constructions.
`toTarget` is an explicit `TensorProduct.productMap` and has no proof
placeholder. `map` is the upstream canonical `AdicContinuous.completionMap`
followed by the complete target's canonical completion equivalence; its current
`sorryAx` dependency is inherited through the Prop-valued adic-continuity and
completion compatibility certificates. `map_comp_algebraMap` is the public
formula consumers should use.

Part (4) deliberately stops at `Function.Bijective (map ...)`. Constructing a
`RingEquiv` with `RingEquiv.ofBijective` would select inverse data from the
deferred bijectivity proof and violate the statement-stage concrete-data rule.
Once that proof is filled, a proof-parametric equivalence constructor can be
added if an actual consumer needs it.

The scalar towers are canonical instance assumptions needed by
`TensorProduct.productMap`; no local replacement algebra structure is exported.

## Exact proof-unit manifest

The following six declarations in
`ReasLib/RingTheory/Completion/BaseChange.lean` have bodies exactly `:= sorry`:

1. `AdicCompletion.BaseChange.toTarget_adicContinuous`
2. `AdicCompletion.BaseChange.map_comp_algebraMap`
3. `AdicCompletion.BaseChange.existsFormallySmoothLift`
4. `AdicCompletion.BaseChange.toTargetSurjectiveOfBaseSurjective`
5. `AdicCompletion.BaseChange.targetFiniteOfBaseFinite`
6. `AdicCompletion.BaseChange.mapBijectiveOfFlat`

The two abbreviations and the two noncomputable maps have explicit bodies.
