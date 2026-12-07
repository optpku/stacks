# Lemma 15.33.6 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `tensor_presentation_cotangent_h1_to_h1_cotangent` | Exposes the canonical left map independently of exactness. |
| `presentationJacobiZariskiLeftSequence` | Packages the two explicit arrows as a short complex while leaving exactness as a property. |
| `comp_presentation_conormal_sequence_exact_of_koszul_regular_kernel` | Recalls clause (1), short exactness of the composite-presentation conormal row. |
| `presentationJacobiZariskiLeftSequence_injective_f_of_koszul_regular_kernel` | Recalls clause (2) atomically as injectivity of the left map. |
| `presentationJacobiZariskiLeftSequence_exact_of_koszul_regular_kernel` | Recalls clause (3) atomically as exactness at the middle object. |

The source layer does not reconstruct maps, hide `ULift` casts, or package an
inverse. The finite hypothesis stays attached only to the Koszul-regular
presentation that requires it.
