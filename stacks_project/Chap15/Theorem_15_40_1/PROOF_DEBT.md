# Theorem 15.40.1 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `regularLocalRing_iff_formallySmooth_for_maximalIdeal_adic_of_charZero` | Recalls the two-way characteristic-zero criterion. |
| `geometricallyRegular_formallySmooth_for_maximalIdeal_adic_tfae_of_charP` | Recalls all five positive-characteristic criteria symmetrically. |

The owner keeps the prime-field and scalar-tower pins local to the TFAE rather
than requiring callers to manage competing `ZMod p` algebra instances.
