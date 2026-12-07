# API Rationale: Lemma 15.85.12

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.TwoTermDeterminant.matrix_det_smul_id_eq_zero` | Matrix-presentation theorem matching the source determinant statement. |
| `CategoryTheory.DerivedCategory.TwoTermDeterminant.endomorphism_det_smul_id_eq_zero` | Basis-independent finite-free endomorphism companion. |
| `CategoryTheory.DerivedCategory.TwoTermDeterminant.matrixCone` | Explicit two-term derived object associated to a concrete square matrix. |

`matrixCone` is concrete data and is owned independently of the annihilation proof.  The
endomorphism theorem is the reusable root; the matrix theorem provides the computational view.
