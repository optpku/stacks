module

public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Model
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology comparisons for filtered right-derived models

This file packages stage, graded-piece, and underlying cohomology comparisons and their compatibility with resolution maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open Functor.RightDerived.Homotopy

noncomputable section

universe w wA wB vA vB uA uB

namespace CategoryTheory.FilteredComplex.RightDerived

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive] [F.PreservesMonomorphisms]
  [Functor.RightDerived.KInjective.HasDerived F]

namespace Model

/-- Evaluation on the actual stage of the mapped resolution, using its subobject representative.
No comparison is selected from an existence statement. -/
noncomputable def stageEvaluation (J : FilteredComplex A) (p : ℤ) :
    ((filteredFunctor F).obj J).stage p ⟶ (F.mapHomologicalComplex (up ℤ)).obj (J.stage p) where
  f n := (DecreasingFilteredObject.mapStageIso F (J.X n) p).hom
  comm' i j _ := (DecreasingFilteredObject.mapStageIso_naturality F (J.d i j) p).symm

/-- Evaluation on the actual graded piece is the degreewise canonical cokernel comparison. -/
noncomputable def gradedPieceEvaluation (J : FilteredComplex A) (p : ℤ) :
    ((filteredFunctor F).obj J).gradedPiece p ⟶
      (F.mapHomologicalComplex (up ℤ)).obj (J.gradedPiece p) where
  f n := DecreasingFilteredObject.mapGradedPiece F (J.X n) p
  comm' i j _ := (DecreasingFilteredObject.mapGradedPiece_naturality F (J.d i j) p).symm

/-- Stage evaluation is the actual degreewise subobject-representative isomorphism. -/
noncomputable def stageEvaluationIso (J : FilteredComplex A) (p : ℤ) :
    ((filteredFunctor F).obj J).stage p ≅
      (F.mapHomologicalComplex (up ℤ)).obj (J.stage p) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => DecreasingFilteredObject.mapStageIso F (J.X n) p)
    (fun i j _ => (DecreasingFilteredObject.mapStageIso_naturality F (J.d i j) p).symm)

@[simp]
theorem stageEvaluationIso_hom (J : FilteredComplex A) (p : ℤ) :
    (stageEvaluationIso F J p).hom = stageEvaluation F J p := rfl

/-- Graded evaluation is invertible on the actual termwise-injective filtered resolution.
Its inverse comes from split cokernels in each degree. -/
noncomputable def gradedPieceEvaluationIso (J : FilteredComplex A)
    [IsTermwiseInjective J] (p : ℤ) :
    ((filteredFunctor F).obj J).gradedPiece p ≅
      (F.mapHomologicalComplex (up ℤ)).obj (J.gradedPiece p) := by
  letI (n : ℤ) : Injective ((J.X n).stage (p + 1)) :=
    IsTermwiseInjective.stage (J := J) (p + 1) n
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => DecreasingFilteredObject.mapGradedPieceIso F (J.X n) p) ?_
  intro i j _
  simp only [DecreasingFilteredObject.mapGradedPieceIso_hom]
  exact (DecreasingFilteredObject.mapGradedPiece_naturality F (J.d i j) p).symm

@[simp]
theorem gradedPieceEvaluationIso_hom (J : FilteredComplex A)
    [IsTermwiseInjective J] (p : ℤ) :
    (gradedPieceEvaluationIso F J p).hom = gradedPieceEvaluation F J p := by
  apply HomologicalComplex.hom_ext
  intro n
  letI : Injective ((J.X n).stage (p + 1)) :=
    IsTermwiseInjective.stage (J := J) (p + 1) n
  exact DecreasingFilteredObject.mapGradedPieceIso_hom F (J.X n) p

/-- Naturality of evaluation on stages. -/
@[reassoc]
theorem stageEvaluation_naturality {J I : FilteredComplex A} (f : J ⟶ I) (p : ℤ) :
    stageMap ((filteredFunctor F).map f) p ≫ stageEvaluation F I p =
      stageEvaluation F J p ≫ (F.mapHomologicalComplex (up ℤ)).map (stageMap f p) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact DecreasingFilteredObject.mapStageIso_naturality F (f.f n) p

/-- Naturality of evaluation on graded pieces. -/
@[reassoc]
theorem gradedPieceEvaluation_naturality {J I : FilteredComplex A} (f : J ⟶ I) (p : ℤ) :
    gradedPieceMap ((filteredFunctor F).map f) p ≫ gradedPieceEvaluation F I p =
      gradedPieceEvaluation F J p ≫
        (F.mapHomologicalComplex (up ℤ)).map (gradedPieceMap f p) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact DecreasingFilteredObject.mapGradedPiece_naturality F (f.f n) p

/-- Actual stage evaluation preserves the inclusion into the evaluated underlying complex. -/
@[reassoc (attr := simp)]
theorem stageEvaluation_stageInclusion (J : FilteredComplex A) (p : ℤ) :
    stageEvaluation F J p ≫ (F.mapHomologicalComplex (up ℤ)).map (J.stageInclusion p) =
      ((filteredFunctor F).obj J).stageInclusion p := by
  apply HomologicalComplex.hom_ext
  intro n
  exact DecreasingFilteredObject.mapStageIso_hom_arrow F (J.X n) p

/-- Cohomology comparisons normalized by the actual resolution morphism and the derived unit.
The normalization is stated after the derived map of `R.ι`, so it requires no inverse data
selected from unproved invertibility. -/
@[stacks 0BKK "cohomology comparison for a filtered right-derived model"]
structure Comparison {K : FilteredComplex A} (R : KInjectiveResolution K) where
  /-- Comparison on every filtration stage. -/
  stageIso : ∀ p n : ℤ,
    ((model F R).stage p).homology n ≅ cochainCohomology F (K.stage p) n
  /-- Comparison on every graded piece. -/
  gradedPieceIso : ∀ p n : ℤ,
    ((model F R).gradedPiece p).homology n ≅ cochainCohomology F (K.gradedPiece p) n
  /-- Comparison on the underlying complex. -/
  underlyingIso : ∀ n : ℤ,
    (model F R).underlying.homology n ≅ cochainCohomology F K.underlying n
  /-- Stage comparison is induced by the resolution and actual K-injective evaluation. -/
  stage_normalization : ∀ p n : ℤ,
    (stageIso p n).hom ≫ cochainCohomologyMap F (stageMap R.ι p) n =
      HomologicalComplex.homologyMap (stageEvaluation F R.complex p) n ≫
        cochainUnitHomology F (R.complex.stage p) n
  /-- Graded comparison is induced by the actual cokernel comparison and derived unit. -/
  gradedPiece_normalization : ∀ p n : ℤ,
    (gradedPieceIso p n).hom ≫ cochainCohomologyMap F (gradedPieceMap R.ι p) n =
      HomologicalComplex.homologyMap (gradedPieceEvaluation F R.complex p) n ≫
        cochainUnitHomology F (R.complex.gradedPiece p) n
  /-- Underlying comparison is induced by the actual resolution and derived unit. -/
  underlying_normalization : ∀ n : ℤ,
    (underlyingIso n).hom ≫ cochainCohomologyMap F (underlyingMap R.ι) n =
      cochainUnitHomology F R.complex.underlying n
  /-- Naturality of the stage comparison with respect to inclusion into the underlying complex. -/
  stageInclusionSq : ∀ p n : ℤ,
    CommSq (HomologicalComplex.homologyMap ((model F R).stageInclusion p) n)
      (stageIso p n).hom (underlyingIso n).hom
      (cochainCohomologyMap F (K.stageInclusion p) n)

/-- Every explicit filtered K-injective resolution admits normalized model comparisons. -/
@[stacks 0BKK "cohomology comparison for a filtered right-derived model"]
theorem Comparison.nonempty {K : FilteredComplex A} (R : KInjectiveResolution K) :
    Nonempty (Comparison F R) := sorry

namespace Comparison

/-- Compatibility of model comparisons along a morphism of filtered K-injective resolutions. -/
@[stacks 0BKK "naturality of filtered right-derived model comparisons"]
structure IsCompatible {K L : FilteredComplex A} {f : K ⟶ L}
    {R : KInjectiveResolution K} {S : KInjectiveResolution L}
    (m : KInjectiveResolution.Map f R S) (P : Comparison F R)
    (Q : Comparison F S) : Prop where
  /-- Naturality on every filtration stage. -/
  stageSq : ∀ p n : ℤ,
    CommSq (HomologicalComplex.homologyMap (FilteredComplex.stageMap (modelMap F m) p) n)
      (P.stageIso p n).hom (Q.stageIso p n).hom
      (cochainCohomologyMap F (FilteredComplex.stageMap f p) n)
  /-- Naturality on every graded piece. -/
  gradedPieceSq : ∀ p n : ℤ,
    CommSq (HomologicalComplex.homologyMap (FilteredComplex.gradedPieceMap (modelMap F m) p) n)
      (P.gradedPieceIso p n).hom (Q.gradedPieceIso p n).hom
      (cochainCohomologyMap F (FilteredComplex.gradedPieceMap f p) n)
  /-- Naturality on the underlying complexes. -/
  underlyingSq : ∀ n : ℤ,
    CommSq (HomologicalComplex.homologyMap (FilteredComplex.underlyingMap (modelMap F m)) n)
      (P.underlyingIso n).hom (Q.underlyingIso n).hom
      (cochainCohomologyMap F (FilteredComplex.underlyingMap f) n)


end Comparison

end Model

end CategoryTheory.FilteredComplex.RightDerived

