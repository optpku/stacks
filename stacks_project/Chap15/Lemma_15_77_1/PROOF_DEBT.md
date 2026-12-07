# API Rationale: Lemma 15.77.1

| Recalled API | Design reason |
|---|---|
| `hom_eq_zero_of_projectiveAmplitude_of_homology_vanishing_ge` | Primitive Hom-vanishing consequence of projective amplitude and upper homology vanishing. |
| `exists_biprod_iso_of_distinguishedTriangle_of_projectiveAmplitude_of_homology_vanishing_ge_succ` | Existence of the biproduct splitting when the vanishing range has the required one-step gap. |
| `existsUnique_biprod_iso_of_distinguishedTriangle_of_projectiveAmplitude_of_homology_vanishing_ge` | Unique compatible splitting in the sharper vanishing range. |

The owner intentionally separates vanishing, existence, and uniqueness so downstream arguments can
request the weakest conclusion.  The chapter adds no selected splitting.
