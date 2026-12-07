# API Rationale: Lemma 15.73.2

| Recalled API | Design reason |
|---|---|
| `CochainComplex.Duality.left_bounded` | Boundedness of the first complex from an explicit exact pairing. |
| `CochainComplex.Duality.right_bounded` | Symmetric boundedness consequence. |
| `CochainComplex.Duality.left_finiteProjective` | Termwise finite-projective consequence for the first complex. |
| `CochainComplex.Duality.right_finiteProjective` | Symmetric termwise consequence. |
| `CochainComplex.Duality.degreewise` | Exact pairing at opposite homogeneous degrees. |
| `CochainComplex.Duality.rightTermIso` | Degreewise identification of the second term with the linear dual of the first. |
| `CochainComplex.Duality.rightTermIso_d_comm` | Signed transpose compatibility for the differential. |
| `CochainComplex.IsBoundedFiniteProjective.exactPairingOf` | Converse construction from a bounded finite-projective witness without a temporary instance. |

The eight source clauses are already split in the owner by mathematical role; no chapter-local
bundled structure or proof body remains.
