# Proof Debt: General Linear Schemes

The polynomial coordinates, determinant localization, universal matrix and its Mathlib canonical
nonsingular inverse, evaluation maps, canonical localization lifts, and the corresponding
functor-of-points equivalences are concrete data. `CoordinateRing.homOfMatrix` supplies the
explicit unit `Matrix.GeneralLinearGroup.det M` to `IsLocalization.Away.lift`; it is not selected
from bijectivity or unique existence. Row maps to punctured affine space use the canonical
open-immersion lift, and global projectivization uses `Proj.fromOfGlobalSections`; neither datum is
selected from unfinished existence or surjectivity proofs.

| Owner module | Proof unit | Required mathematical content |
| --- | --- | --- |
| `ReasLib.LinearAlgebra.Matrix.GeneralLinearGroup` | `Matrix.GeneralLinearGroup.{rowIdeal_eq_top,columnIdeal_eq_top}` | Use the two inverse laws to prove, symmetrically, that every row and every column of an arbitrary invertible matrix generates the unit ideal. |
| `CoordinateRing` | `localizedGenericMatrix_apply`, `det_localizedGenericMatrix`, `det_localizedGenericMatrix_isUnit`, `universalMatrix_apply`, `matrixEval_coordinate`, `det_eq_matrixEval_determinant`, `matrixEval_determinant_isUnit` | Prove the localized coordinate readout and determinant evaluation used to register invertibility of the localized generic matrix. The generic entry readout comes directly from `Matrix.mvPolynomialX_apply`; Mathlib's canonical nonsingular inverse supplies the inverse data and both multiplication laws once the determinant-unit fact is available. |
| `CoordinateRing` | `CoordinateRing.{homOfMatrix_algebraMap, homOfMatrix_localizedCoordinate, homOfMatrix_comp_algebraMap, matrixOfHom_apply, homOfMatrix_matrixOfHom, matrixOfHom_homOfMatrix, homEquiv_left_inv, homOfMatrix_commutes, algHomOfMatrix_matrixOfAlgHom, matrixOfAlgHom_algHomOfMatrix}` | Establish that the canonical localization lift extends matrix evaluation and is inverse to evaluation of the universal matrix, in both ring-homomorphism and algebra-homomorphism presentations. |
| `CoordinateRing` | `CoordinateRing.{existsUnique_hom, existsUnique_algHom}` | Derive unique-existence views of the concrete functor-of-points equivalences. Both bijectivity views are inherited directly from those equivalences. |
| `Scheme` | `toMatrixSpace_isOpenImmersion`, `matrixSpaceOpenIso_hom_toMatrixSpace`, `toMatrixSpace_opensRange`, `toMatrixSpace_toBase`, `schemeOver_left`, `schemeOver_hom` | Identify the determinant basic open and verify the maps to matrix space and `Spec(R)`. |
| `Scheme` | `HomOver.Compatible.{homOfMatrix_w, homOfMatrix_matrixOfHom, matrixOfHom_homOfMatrix}`, `HomOver.matrixOfHom_apply` | Package the explicit coordinate-ring lift as a compatible map, prove it inverse to universal-matrix evaluation, and expose the evaluated-entry readout. `HomOver.equiv` then composes this bridge with the existing `Scheme.OverSpec.homEquiv`; its inverse laws are inherited rather than reproved. |
| `Scheme` | `HomOver.existsUnique`, `HomOver.matrixOfHom_comp` | Derive the unique-existence view and prove naturality. Bijectivity is inherited directly from `HomOver.equiv`. |
| `Row` | `ideal_eq_span_localizedCoordinate`, `ideal_eq_top`, `coordinateComap_X`, `toAffineSpace_toBase`, `toAffineSpace_range_subset_punctured`, `IsPuncturedLift.{canonical, eq, toBase, surjective}`, `existsUnique_toPuncturedAffineSpace`, `toPuncturedAffineSpace_ι`, `toPuncturedAffineSpace_toBase`, `toPuncturedAffineSpace_surjective` | Identify the generic matrix row with its localized coordinate family, then verify the explicit universal-property lift to the punctured open. `ideal_eq_top` specializes the generic invertible-matrix theorem behind a stable theorem interface. |
| `Row` | `IsPuncturedLift.{projectivization_surjective, projectivization_toBase}`, `toProjectiveSpace_toBase` | Combine a row lift with any locally characterized standard projectivization and specialize to the explicit canonical maps. Surjectivity of the canonical composite is inferred from the two factor instances. |
| `FirstRow` | `coordinateComap_X`, `toAffineSpace_toBase`, `toPuncturedAffineSpace_ι`, `toPuncturedAffineSpace_toBase`, `toProjectiveSpace_toBase` | Specialize the generic row readouts behind stable simp and reassociation interfaces. The data maps remain reducible specializations of `Row`; `ideal_eq_top` and `toAffineSpace_range_subset_punctured` remain transparent proposition-valued bridges rather than second proof owners. |
| `Two` | `det_eq_ad_sub_bc`, `localizedDeterminant_eq_ad_sub_bc`, `localizedDeterminant_isUnit` | Prove the polynomial and localized `ad - bc` formulas and the unit property of the localized determinant. |
| `Two` | `toAffinePlaneComap_x`, `toAffinePlaneComap_y`, `toPuncturedAffinePlane_ι`, `toProjectiveLine_toBase` | Expose the rank-two coordinate and geometric readouts as stable simp and reassociation interfaces. Their proofs specialize `FirstRow`; the affine, punctured-affine, and projective morphisms themselves remain transparent data. Canonical surjectivity instances and affineness are inherited from shared owners. |

The `sorryAx` visible when auditing `universalMatrix` is confined to the determinant-unit proof
consumed by Mathlib's `Matrix.GeneralLinearGroup.mk''`; its value is the explicit localized generic
matrix and its inverse is Mathlib's proof-independent nonsingular inverse. The `sorryAx` reported for the functor-of-points
equivalences is carried by extension, compatibility, and inverse-law proof fields; their forward
and inverse maps are the explicit universal-matrix evaluation and canonical localization lift.
