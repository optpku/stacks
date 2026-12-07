# Proof Debt: Monoidal Tor-Amplitude

The five object properties in this owner are explicit predicates built from fixed-right derived
tensor tests. They contain no selected complex, tensor functor, interval, or comparison map.
Every row below is a proposition-valued law or an object-property instance.

The owner-level `#print axioms` audit reports inherited `sorryAx` from the canonical
`DerivedTensor.Right.Has` construction. None of the five predicate bodies contains `sorry`, and
this leaf adds no non-Prop witness or computational field to that inherited data owner.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `TorAmplitude` | `hasTorAmplitudeIn_iff` | Unfold the infimum of the lower and upper object properties. |
| `TorAmplitude` | `hasTorAmplitudeIn_iff_homology` | Combine the lower and upper t-structure homology criteria outside `Set.Icc a b`. |
| `TorAmplitude` | `HasTorAmplitudeIn.hasTorAmplitudeGE` | Project the lower component of the interval predicate. |
| `TorAmplitude` | `HasTorAmplitudeIn.hasTorAmplitudeLE` | Project the upper component of the interval predicate. |
| `TorAmplitude` | `HasTorAmplitudeIn.tensorSingle_isGE` | Evaluate the lower property at one degree-zero test object. |
| `TorAmplitude` | `HasTorAmplitudeIn.tensorSingle_isLE` | Evaluate the upper property at one degree-zero test object. |
| `TorAmplitude` | `HasTorAmplitudeGE.mono` | Use monotonicity of `IsGE`. |
| `TorAmplitude` | `HasTorAmplitudeLE.mono` | Use monotonicity of `IsLE`. |
| `TorAmplitude` | `HasTorAmplitudeIn.mono` | Enlarge both interval endpoints. |
| `TorAmplitude` | `HasTorAmplitudeGE.ofIso` | Transport each tensor test and its lower bound across an isomorphism. |
| `TorAmplitude` | `HasTorAmplitudeLE.ofIso` | Transport each tensor test and its upper bound across an isomorphism. |
| `TorAmplitude` | `HasTorAmplitudeIn.ofIso` | Combine the lower and upper isomorphism transports. |
| `TorAmplitude` | `hasFiniteTorDimension_iff` | Rewrite membership in the indexed supremum as existence of two endpoints. |
| `TorAmplitude` | `HasTorAmplitudeIn.hasFiniteTorDimension` | Insert a fixed interval into the indexed supremum. |
| `TorAmplitude` | `HasFiniteTorDimension.ofIso` | Transport a witnessing interval across an isomorphism. |
| `TorAmplitude` | `hasTorDimensionLE_iff` | Unfold the degree-zero interval convention `[-d, 0]`. |
| `TorAmplitude` | `HasTorDimensionLE.mono` | Enlarge `[-d, 0]` to `[-e, 0]` when `d ≤ e`. |
| `TorAmplitude` | `HasTorDimensionLE.ofIso` | Apply the single functor to an isomorphism and transport its interval. |
| `TorAmplitude` | `torDimensionLE_isClosedUnderIsomorphisms` | Package `HasTorDimensionLE.ofIso`. |
| `TorAmplitude` | `torAmplitudeGE_isClosedUnderIsomorphisms` | Package `HasTorAmplitudeGE.ofIso`. |
| `TorAmplitude` | `torAmplitudeLE_isClosedUnderIsomorphisms` | Package `HasTorAmplitudeLE.ofIso`. |

The two remaining isomorphism-closure instances in the Lean file already have complete proofs and
introduce no additional proof debt.
