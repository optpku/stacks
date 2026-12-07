# Lemma 15.65.7 integration

| Recalled API | Design reason |
|---|---|
| `isMPseudoCoherent_of_homology_isZero_ge` | Owns the pure vanishing clause. |
| `isMPseudoCoherent_of_homology_isZero_gt_and_finite` | Owns the finite top-homology clause. |
| `isMPseudoCoherent_of_homology_isZero_gt_add_one_and_finite` | Owns the finite top-and-next-homology clause. |

The chapter facade has no proof unit; the three atomic owners avoid a duplicate TFAE wrapper.
