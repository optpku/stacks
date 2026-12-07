# Proof Debt: Tor-Amplitude under Shift

The declarations in this leaf are proposition-valued shift laws and the canonical
object-property instance assembled from them.  They introduce no new shifted object or
comparison morphism.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `TorAmplitude/Shift` | `hasTorAmplitudeGE_shift_iff` | Commute fixed-right derived tensor with cohomological shift and translate the `IsGE` bound. |
| `TorAmplitude/Shift` | `hasTorAmplitudeLE_shift_iff` | Commute fixed-right derived tensor with cohomological shift and translate the `IsLE` bound. |
| `TorAmplitude/Shift` | `hasTorAmplitudeIn_shift_iff` | Combine the lower- and upper-bound shift equivalences through `hasTorAmplitudeIn_iff`. |
| `TorAmplitude/Shift` | `hasFiniteTorDimension_shift_iff` | Transport a witnessing finite interval across a shift and its inverse. |
| `TorAmplitude/Shift` | `finiteTorDimension_isStableUnderShift` | Package `hasFiniteTorDimension_shift_iff` as object-property shift stability. |
