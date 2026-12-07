# Proof Debt: Flat Boundary Cokernels

The declarations in `FlatCokernel.lean` are proposition-valued bridges; the concrete opcycles and
differential-cokernel objects remain Mathlib/ReasLib data owners.

The API deliberately exposes both `opcycles` and differential-cokernel conclusions: opcycles is
the canonical truncation boundary object, while source-facing resolution code uses the isomorphic
incoming differential cokernel. The `GE` statements are primitive; the interval statements are
ergonomic projections from the lower endpoint.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `TorAmplitude/FlatCokernel` | `ofExactAtTensorSingle` | Apply the abstract termwise-flat opcycles criterion and convert categorical flatness to `Module.Flat`. |
| `TorAmplitude/FlatCokernel` | `ofTorAmplitudeGE` | Use a bounded-above termwise-flat representative to compute derived tensor homology and derive the exactness hypothesis below the lower Tor bound. |
| `TorAmplitude/FlatCokernel` | `ofTorAmplitudeIn` | Obtain the lower bound from the interval and apply the canonical opcycles owner `ofTorAmplitudeGE`; the `_cokernel` bridge transports across `opcyclesIsoCokernel`. |
| `TorAmplitude/FlatCokernel` | `ofTorAmplitudeIn_cokernel` | Transport the canonical opcycles conclusion across `opcyclesIsoCokernel` and convert categorical flatness back to `Module.Flat` for the incoming differential cokernel. |
| `TorAmplitude/FlatCokernel` | `ofTorAmplitudeGE_cokernel` | Transport the flat opcycles conclusion across `opcyclesIsoCokernel` and convert categorical flatness back to `Module.Flat` for the incoming differential cokernel. |
| `TorAmplitude/FlatCokernel/Relative` | `ofTorAmplitudeGEAlong`, `ofTorAmplitudeInAlong` | Apply the absolute opcycles theorem after restriction of scalars; transfer boundedness and Tor amplitude through the canonical derived restriction comparison, then expose the result as `Module.FlatAlong`. |
| `TorAmplitude/FlatCokernel/Relative` | `ofTorAmplitudeGEAlong_cokernel`, `ofTorAmplitudeInAlong_cokernel` | Preserve the source-facing differential-cokernel conclusions by transporting the canonical opcycles result across `DifferentialCokernel.restrictScalarsIso`, then identify the restricted action with `Module.FlatAlong`. |
| `TorAmplitude/FlatCokernel/Relative` | `ofTorAmplitudeGEOver`, `ofTorAmplitudeInOver` | Specialize the canonical opcycles owners to `algebraMap`; no separate mathematical construction is required. |
| `TorAmplitude/FlatCokernel/Relative` | `ofTorAmplitudeGEOver_cokernel`, `ofTorAmplitudeInOver_cokernel` | Specialize the differential-cokernel bridges to `algebraMap` and retain the canonical `Module.FlatAlong` conclusion. |

`CochainComplex.DifferentialCokernel.restrictScalarsIso` is concrete comparison data and has no
proof debt or `sorryAx` dependency.

## Proof-unit manifest

The five declarations in
`ReasLib/Algebra/Homology/DerivedCategory/TorAmplitude/FlatCokernel.lean` listed in the first five
rows above have body exactly `:= sorry`.
