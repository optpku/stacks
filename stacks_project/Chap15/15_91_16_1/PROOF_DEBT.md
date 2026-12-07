# API Rationale: 15.91.16.1

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.FormalGluing.Single.Pullback` | The pullback is the canonical degree-zero reconstructed module and is named as concrete data for reuse outside the exact sequence. |
| `LocalizedModule.Away.FormalGluing.Single.differential` | The Cech difference map is exposed independently so kernels, ranges, and naturality can be stated without unfolding the sequence. |
| `LocalizedModule.Away.FormalGluing.Single.h0` | Naming the kernel of the differential records the intrinsic `H0` object rather than choosing an equivalent presentation. |
| `LocalizedModule.Away.FormalGluing.Single.h0Sequence` | The maps and zero relations are packaged as the canonical sequence object used by exactness consumers. |
| `LocalizedModule.Away.FormalGluing.Single.h0Sequence_shortExact_of_glueingPair` | Short exactness is the sharp property supplied by the ring glueing condition and remains separate from the concrete sequence data. |

The owner follows the concrete-data boundary: pullback, differential, kernel object, and sequence
are explicit definitions, while short exactness is Prop-valued. No source-specific completion or
torsion assumptions are imposed on this generic formal-glueing layer.
