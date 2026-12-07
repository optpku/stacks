# Lemma 15.28.4 API rationale

This entry is a recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `KoszulComplex.matrixLinearCombinationIso` | Packages explicit transpose and inverse-transpose Koszul maps; no inverse is selected from a bare bijectivity theorem. |
| `KoszulComplex.linearForm_matrixTranspose` | Records the coordinate convention for the reverse map. |
| `KoszulComplex.linearForm_matrixTranspose_comp_inv` | Records the compatibility required by the forward map. |
| `KoszulComplex.matrixLinearCombinationIso_hom_f` | Exposes the degreewise inverse-transpose component. |

`Invertible x` is retained because it supplies explicit inverse-matrix data in
the form expected by Mathlib.
