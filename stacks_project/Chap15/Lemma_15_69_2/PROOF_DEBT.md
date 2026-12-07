# Lemma 15.69.2 integration

This facade contains only a tagged check and has no chapter-local proof or data debt.

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.projectiveAmplitudeIn_ext_vanishing_tfae` | One `List.TFAE` keeps projective support, Ext vanishing outside `[-b,-a]`, upper cohomology plus Ext bounds, and the boundary-Ext criterion in one recognition principle, preventing sign and endpoint drift across pairwise iff lemmas. |

The theorem needs only `[Ring R]`; no Noetherian or finiteness hypothesis belongs in this API.
