# Lemma 15.28.10 API rationale

This entry is a recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `KoszulComplex.coprodScalarMul_exists_homotopyEquiv` | Specializes the scalar-product cofiber theorem to a Koszul complex of an arbitrary linear form. |
| `ChainComplex.homotopyCofiber.exists_homotopyEquiv_smul_mul` | Keeps the general homological owner visible for non-Koszul reuse. |

Both declarations keep the connecting map existential because it is not
canonical and downstream arguments need only homotopy type.
