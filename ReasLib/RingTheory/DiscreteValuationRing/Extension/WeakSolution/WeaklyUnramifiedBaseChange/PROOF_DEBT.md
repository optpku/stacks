# Proof debt: weakly unramified totally ramified base change

This leaf owns the 09ER base-change theorem and the 09EY normalized source-tower interface used by
later ramification-elimination arguments.

## Proof-unit manifest

| Declaration | Canonical route | Status |
| --- | --- | --- |
| `DVR.BaseChange.WeaklyUnramifiedTower.left` | Project `WeaklyUnramifiedTower.weak_left`. | `:= sorry` proposition |
| `DVR.BaseChange.WeaklyUnramifiedTower.right` | Project `WeaklyUnramifiedTower.weak_right`. | `:= sorry` proposition |
| `DVR.BaseChange.WeaklyUnramifiedTower.spec` | Pair the two structure projections. | `:= sorry` proposition |
| `DVR.BaseChange.SourceTower.spec` | Pair the two tensor-field fields and return the bundled normalized tower. | `:= sorry` proposition |
| `DVR.BaseChange.SourceTower.composite_isField` | Transport `right_isField` through `FieldExtension.TensorProduct.composite_isField_iff`. | `:= sorry` proposition |
| `DVR.BaseChange.SourceTower.left` | Project the first weakly unramified map from `SourceTower.normalized` with the explicit structure fields. | `:= sorry` proposition |
| `DVR.BaseChange.SourceTower.right` | Project the second weakly unramified map from `SourceTower.normalized` with the explicit structure fields. | `:= sorry` proposition |
| `DVR.BaseChange.SourceTower.toWeakSolution` | Compare raw and reduced finite-separable tensor products, identify the unique branch, compose adjacent ramification indices, and apply the idealwise weak-solution criterion. | `:= sorry` proposition |
| `DVR.BaseChange.integralClosure_isDVR_of_totallyRamified` | Combine the Dedekind integral-closure theorem with the unique branch supplied by total ramification. | `:= sorry` proposition |
| `DVR.BaseChange.tensorField_of_weaklyUnramified_of_totallyRamified` | Use the finite-separable tensor decomposition; total ramification and weak unramifiedness force a single field factor. | `:= sorry` proposition |
| `DVR.BaseChange.target_isDomain_of_weaklyUnramified_of_totallyRamified` | Identify the reduced tensor product with the raw tensor field and use domainhood of an integral closure in a field. | `:= sorry` proposition |
| `DVR.BaseChange.target_isDVR_of_weaklyUnramified_of_totallyRamified` | Make the target normalization a local Dedekind domain using the transported unique branch. | `:= sorry` proposition |
| `DVR.BaseChange.weakSolution_of_weaklyUnramified_of_totallyRamified` | Identify the sole normalized branch and prove its maximal-ideal equality by base-change ramification-index preservation. | `:= sorry` proposition |

All thirteen deferred declarations are in
`ReasLib/RingTheory/DiscreteValuationRing/Extension/WeakSolution/WeaklyUnramifiedBaseChange.lean`.
Each has one immediately following `Proof strategy:` comment. The proof-filling stage must keep the
raw-to-reduced tensor comparison explicit; it must not install a global field or algebra instance
for a tensor product with multiple possible orientations.

## Data audit

`WeaklyUnramifiedTower` and `SourceTower` are proposition-valued structures. Their fields record
existing field, domain, DVR, extension, and weak-ramification facts; they do not choose ring
carriers, tensor-product maps, branches, or normalizations. The concrete algebra maps referenced in
`SourceTower` are the explicit `integralClosure.BaseChange.rawAlgebra` and `towerAlgebra` owners.
Consequently all current debt is proposition-valued.
