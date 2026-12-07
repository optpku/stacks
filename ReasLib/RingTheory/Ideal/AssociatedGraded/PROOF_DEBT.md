# Associated-graded proof debt

This manifest lists every direct `sorry` in the
`ReasLib.RingTheory.Ideal.AssociatedGraded` module tree. Each line is one
proof unit. No carrier, map, quotient, equivalence, or other computational
field is directly filled by `sorry`; some such data depends transitively on
the proposition-valued obligations listed here.

## Basic (12)

- `Ideal.AssociatedGraded.definingIdeal_le_comap`
- `Ideal.AssociatedGraded.map_mk`
- `Ideal.AssociatedGraded.definingIdeal_isHomogeneous`
- `Ideal.AssociatedGraded.degreeOne_mem_grade`
- `Ideal.AssociatedGraded.map_mem_grade`
- `Ideal.AssociatedGraded.grade_isInternal`
- `Ideal.AssociatedGraded.stage_zero_eq_top`
- `Ideal.AssociatedGraded.mem_stage_zero`
- `Ideal.AssociatedGraded.stage_succ_eq_smul`
- `Ideal.AssociatedGraded.pow_smul_stage_eq`
- `Ideal.AssociatedGraded.pow_smul_denominator_eq`
- `Ideal.AssociatedGraded.internalDenominator_eq_denominator`

## DegreeZero (4)

- `Ideal.AssociatedGraded.gradeZeroAlgebraMap_surjective`
- `Ideal.AssociatedGraded.gradeZeroAlgebraMap_ker`
- `Ideal.AssociatedGraded.gradeZero_algebraMap_quotient`
- `Ideal.AssociatedGraded.gradeZero_algebraMap_quotient_surjective`

## DegreeZeroModule (2)

- `Ideal.AssociatedGraded.scalarTowerGradeZeroQuotient`
- `Ideal.AssociatedGraded.mem_gradeZeroIntGrade`

## Functoriality (7)

- `Ideal.AssociatedGraded.mapGrade_coe`
- `Ideal.AssociatedGraded.mapGradeLinear.map_add'`
- `Ideal.AssociatedGraded.mapGradeLinear.map_smul'`
- `Ideal.AssociatedGraded.mapGradeLinear_apply`
- `Ideal.AssociatedGraded.map_comp`
- `Ideal.AssociatedGraded.mapGrade_comp`
- `Ideal.AssociatedGraded.mapGradeLinear_comp`

## Generation (2)

- `Ideal.AssociatedGraded.stageClass_mem_span_grade_one_of_pos`
- `Ideal.AssociatedGraded.span_grade_one_eq_irrelevant`

## Hilbert (6)

- `Ideal.AssociatedGraded.piece_length_eq_phi`
- `Ideal.AssociatedGraded.piece_finite`
- `Ideal.AssociatedGraded.intGradeLength_eq_zero_of_neg`
- `Ideal.AssociatedGraded.intGradeLength_eq_phi_of_nonneg`
- `Ideal.AssociatedGraded.intGradeLength_eventuallyEq_phi`
- `Ideal.AssociatedGraded.intGradeLength_isNumericalPolynomial`

## Localization (6)

- `Ideal.AssociatedGraded.localizedStage_eq`
- `Ideal.AssociatedGraded.localizedStageEquiv_mk`
- `Ideal.AssociatedGraded.localizedStageEquiv_map_denominator`
- `Ideal.AssociatedGraded.localizedPieceEquiv_mk`
- `Ideal.AssociatedGraded.localizationMap_isBaseChange`
- `Ideal.AssociatedGraded.localizedGradedModuleEquiv_mk_lof`

## Module (24)

- `Ideal.AssociatedGraded.smul_mem_stage`
- `Ideal.AssociatedGraded.smulStage_denominator_le`
- `Ideal.AssociatedGraded.pieceSMulFromStage_mk`
- `Ideal.AssociatedGraded.pieceSMulFromStage_add`
- `Ideal.AssociatedGraded.pieceSMulFromStage_smul`
- `Ideal.AssociatedGraded.pieceSMulLinearFromStage_denominator_le`
- `Ideal.AssociatedGraded.pieceSMul_mk`
- `Ideal.AssociatedGraded.pieceSMul_assoc`
- `Ideal.AssociatedGraded.gradeEquivPiece_mul`
- `Ideal.AssociatedGraded.gradeEquivPiece_one`
- `Ideal.AssociatedGraded.gradeSMul_stageClass`
- `Ideal.AssociatedGraded.gradeSMul_assoc`
- `Ideal.AssociatedGraded.piece_one_smul`
- `Ideal.AssociatedGraded.piece_mul_smul`
- `Ideal.AssociatedGraded.piece_smul_add`
- `Ideal.AssociatedGraded.piece_smul_zero`
- `Ideal.AssociatedGraded.piece_add_smul`
- `Ideal.AssociatedGraded.piece_zero_smul`
- `Ideal.AssociatedGraded.scalarTowerQuotientRing`
- `Ideal.AssociatedGraded.moduleGrade_isInternal`
- `Ideal.AssociatedGraded.gradedSMulModuleGrade`
- `Ideal.AssociatedGraded.intGrade_eq_moduleGrade_of_nonneg`
- `Ideal.AssociatedGraded.intGrade_eq_bot_of_neg`
- `Ideal.AssociatedGraded.pieceEquivIntGrade_coe`

## Presentation (1)

- `Ideal.AssociatedGraded.Presentation.map_surjective`

## StageClass (13)

- `Ideal.AssociatedGraded.stageMonomial_mem_rees`
- `Ideal.AssociatedGraded.stageClass_mem_grade`
- `Ideal.AssociatedGraded.stage_mul_mem`
- `Ideal.AssociatedGraded.stageClass_mul`
- `Ideal.AssociatedGraded.stageClassLinear_coe`
- `Ideal.AssociatedGraded.coeff_mem_pow_succ_of_mem_definingIdeal`
- `Ideal.AssociatedGraded.monomial_mem_definingIdeal`
- `Ideal.AssociatedGraded.stageClass_eq_zero_iff`
- `Ideal.AssociatedGraded.stageClassLinear_surjective`
- `Ideal.AssociatedGraded.stageClassLinear_ker`
- `Ideal.AssociatedGraded.gradeEquivPiece_stageClass`
- `Ideal.AssociatedGraded.gradeEquivPiece_stageClassLinear`
- `Ideal.AssociatedGraded.stageClass_zero`

## Cokernel.ArtinRees (12)

- `Ideal.AssociatedGraded.Cokernel.stageMap_mem`
- `Ideal.AssociatedGraded.Cokernel.pieceMap_ker`
- `Ideal.AssociatedGraded.Cokernel.pieceMap_surjective`
- `Ideal.AssociatedGraded.Cokernel.denominator_eq_of_congr_mod_pow_and_artinRees`
- `Ideal.AssociatedGraded.Cokernel.linearInvMap_comp_linearMap`
- `Ideal.AssociatedGraded.Cokernel.linearMap_comp_linearInvMap`
- `Ideal.AssociatedGraded.Cokernel.linearEquiv_lof`
- `Ideal.AssociatedGraded.Cokernel.linearMap_map_smul`
- `Ideal.AssociatedGraded.Cokernel.linearInvMap_map_smul`
- `Ideal.AssociatedGraded.Cokernel.map_comp_invMap`
- `Ideal.AssociatedGraded.Cokernel.invMap_comp_map`
- `Ideal.AssociatedGraded.Cokernel.equiv_lof`
