# Lemma 15.67.2 integration

This facade recalls the FlatCokernel owner under tag `0653` and owns no proof unit.

| Recalled API | Design reason |
|---|---|
| `FlatCokernel.ofTorAmplitudeIn_cokernel` | The typed source view concludes flatness of the literal incoming-differential cokernel in degree `a`, matching textbook notation without changing the canonical owner. |
| `FlatCokernel.ofTorAmplitudeGE` | The lower-bound-only theorem is the stronger reusable core because no irrelevant upper endpoint is needed for the boundary opcycles object. |
| `FlatCokernel.ofTorAmplitudeGE_cokernel` | This companion transports the one-sided result from canonical opcycles to the differential-cokernel presentation used by resolutions. |
| `FlatCokernel.ofTorAmplitudeIn` | The finite-interval convenience theorem directly consumes the hypothesis naturally available in the source and returns the canonical homological object. |
| `CochainComplex.opcyclesIsoCokernel` | The named isomorphism is canonical comparison data shared by truncation and resolution clients, so the facade does not recreate it. |

Opcycles and differential-cokernel APIs remain separate because downstream arguments naturally use
both representatives.
