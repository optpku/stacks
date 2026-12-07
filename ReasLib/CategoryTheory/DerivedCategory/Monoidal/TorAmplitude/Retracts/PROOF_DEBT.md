# Proof Debt: Retracts and Tor-Amplitude

These declarations transport proposition-valued Tor-amplitude bounds across existing retract
and biproduct data.  They do not choose a retraction or construct a biproduct.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `TorAmplitude/Retracts` | `torAmplitudeGE_isStableUnderRetracts` | Show that fixed-right derived tensor preserves retracts and that `IsGE` descends to retracts. |
| `TorAmplitude/Retracts` | `torAmplitudeLE_isStableUnderRetracts` | Show that fixed-right derived tensor preserves retracts and that `IsLE` descends to retracts. |
| `TorAmplitude/Retracts` | `HasTorAmplitudeGE.ofRetract` | Apply lower-bound retract stability to an explicit retract. |
| `TorAmplitude/Retracts` | `HasTorAmplitudeLE.ofRetract` | Apply upper-bound retract stability to an explicit retract. |
| `TorAmplitude/Retracts` | `HasTorAmplitudeIn.ofRetract` | Transport both endpoints of a fixed interval across a retract. |
| `TorAmplitude/Retracts` | `HasFiniteTorDimension.ofRetract` | Transport a witnessing finite interval across a retract. |
| `TorAmplitude/Retracts` | `TorAmplitude.summands_of_biprod` | Use the two canonical biproduct retracts to obtain both summand bounds. |
| `TorAmplitude/Retracts` | `TorAmplitude.left_of_biprod` | Project the left conclusion of `TorAmplitude.summands_of_biprod`. |
| `TorAmplitude/Retracts` | `TorAmplitude.right_of_biprod` | Project the right conclusion of `TorAmplitude.summands_of_biprod`. |

The stable-under-retract instances are the generic roots. Explicit `ofRetract` theorems provide a
direct term API, and the biproduct results specialize to the two canonical retractions without
constructing new retract data.

## Proof-unit manifest

All nine declarations in
`ReasLib/CategoryTheory/DerivedCategory/Monoidal/TorAmplitude/Retracts.lean`
have body exactly `:= sorry`.
