module

public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Model.Comparison.Definition
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Global
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality formulas for filtered right-derived comparisons

These formulas solve the selected comparison squares for the model homology maps.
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

namespace Model.Comparison

/-- A quasi-isomorphism is inverted by total right-derived cohomology.
This uses the localization's proved inversion property, rather than an assumed `IsIso`. -/
theorem cochainCohomologyMap_isIso {C D : CochainComplex A ℤ}
    (j : C ⟶ D) [QuasiIso j] (n : ℤ) : IsIso (cochainCohomologyMap F j n) := by
  letI : IsIso (DerivedCategory.Q.map j) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A j).2 inferInstance
  change IsIso ((DerivedCategory.homologyFunctor B n).map
    ((functor F).map (DerivedCategory.Q.map j)))
  infer_instance

/-- Normalization forces naturality for every commuting resolution square.
Only the target resolution map needs to be a quasi-isomorphism in this cancellation argument. -/
theorem naturality_of_normalization
    {C D I J : CochainComplex A ℤ} (i : C ⟶ I) (j : D ⟶ J) [QuasiIso j]
    (f : C ⟶ D) (g : I ⟶ J) (hij : i ≫ g = f ≫ j)
    {V W : CochainComplex B ℤ} (h : V ⟶ W)
    (ei : V ⟶ (F.mapHomologicalComplex (up ℤ)).obj I)
    (ej : W ⟶ (F.mapHomologicalComplex (up ℤ)).obj J)
    (he : h ≫ ej = ei ≫ (F.mapHomologicalComplex (up ℤ)).map g)
    (n : ℤ) (P : V.homology n ≅ cochainCohomology F C n)
    (Q : W.homology n ≅ cochainCohomology F D n)
    (hP : P.hom ≫ cochainCohomologyMap F i n =
      HomologicalComplex.homologyMap ei n ≫ cochainUnitHomology F I n)
    (hQ : Q.hom ≫ cochainCohomologyMap F j n =
      HomologicalComplex.homologyMap ej n ≫ cochainUnitHomology F J n) :
    HomologicalComplex.homologyMap h n ≫ Q.hom =
      P.hom ≫ cochainCohomologyMap F f n := by
  letI := cochainCohomologyMap_isIso F j n
  apply (cancel_mono (cochainCohomologyMap F j n)).1
  erw [Category.assoc, hQ, ← Category.assoc,
    ← HomologicalComplex.homologyMap_comp, he, HomologicalComplex.homologyMap_comp,
    Category.assoc, cochainUnitHomology_naturality, ← Category.assoc, ← hP]
  simp only [Category.assoc, cochainCohomologyMap, ← Functor.map_comp]
  change (P.hom ≫ (cochainCohomologyFunctor F n).map i) ≫
    (cochainCohomologyFunctor F n).map g =
      P.hom ≫ (cochainCohomologyFunctor F n).map (f ≫ j)
  rw [Category.assoc, ← Functor.map_comp, hij]

/-- Canonical normalized model comparisons commute with every morphism of resolutions.
Callers need not assume the comparison squares. -/
theorem isCompatible
    {K L : FilteredComplex A} {f : K ⟶ L}
    {R : KInjectiveResolution K} {S : KInjectiveResolution L}
    (m : KInjectiveResolution.Map f R S) (P : Comparison F R) (Q : Comparison F S) :
    IsCompatible F m P Q := by
  letI := S.quasiIso
  refine ⟨?_, ?_, ?_⟩
  · intro p n
    refine ⟨naturality_of_normalization F (stageMap R.ι p) (stageMap S.ι p)
      (stageMap f p) (stageMap m.hom p) ?_ (stageMap (modelMap F m) p)
      (stageEvaluation F R.complex p) (stageEvaluation F S.complex p)
      (stageEvaluation_naturality F m.hom p) n (P.stageIso p n) (Q.stageIso p n)
      (P.stage_normalization p n) (Q.stage_normalization p n)⟩
    simpa only [stageMap_comp] using congrArg (fun a => stageMap a p) m.ι_naturality
  · intro p n
    letI := IsQuasiIso.gradedPiece S.ι p
    refine ⟨naturality_of_normalization F (gradedPieceMap R.ι p) (gradedPieceMap S.ι p)
      (gradedPieceMap f p) (gradedPieceMap m.hom p) ?_ (gradedPieceMap (modelMap F m) p)
      (gradedPieceEvaluation F R.complex p) (gradedPieceEvaluation F S.complex p)
      (gradedPieceEvaluation_naturality F m.hom p) n
      (P.gradedPieceIso p n) (Q.gradedPieceIso p n)
      (P.gradedPiece_normalization p n) (Q.gradedPiece_normalization p n)⟩
    simpa only [Functor.map_comp] using
      congrArg ((gradedPieceFunctor p).map) m.ι_naturality
  · intro n
    refine ⟨naturality_of_normalization F (underlyingMap R.ι) (underlyingMap S.ι)
      (underlyingMap f) (underlyingMap m.hom) ?_ (underlyingMap (modelMap F m))
      (𝟙 _) (𝟙 _) (by
        change (F.mapHomologicalComplex (up ℤ)).map (underlyingMap m.hom) ≫ 𝟙 _ =
          𝟙 _ ≫ (F.mapHomologicalComplex (up ℤ)).map (underlyingMap m.hom)
        simp) n (P.underlyingIso n) (Q.underlyingIso n)
      ?_ ?_⟩
    · simpa only [underlyingMap_comp] using congrArg underlyingMap m.ι_naturality
    · erw [HomologicalComplex.homologyMap_id, Category.id_comp]
      exact P.underlying_normalization n
    · erw [HomologicalComplex.homologyMap_id, Category.id_comp]
      exact Q.underlying_normalization n

/-- Normalized comparisons for a fixed resolution have identical stage comparisons. -/
theorem stageIso_unique {K : FilteredComplex A} {R : KInjectiveResolution K}
    (P Q : Comparison F R) (p n : ℤ) : P.stageIso p n = Q.stageIso p n := by
  letI := R.quasiIso
  letI := cochainCohomologyMap_isIso F (stageMap R.ι p) n
  apply Iso.ext
  apply (cancel_mono (cochainCohomologyMap F (stageMap R.ι p) n)).1
  rw [P.stage_normalization, Q.stage_normalization]

/-- Normalization rules out independently changing the coordinates of a graded comparison. -/
theorem gradedPieceIso_unique {K : FilteredComplex A} {R : KInjectiveResolution K}
    (P Q : Comparison F R) (p n : ℤ) : P.gradedPieceIso p n = Q.gradedPieceIso p n := by
  letI := R.quasiIso
  letI := IsQuasiIso.gradedPiece R.ι p
  letI := cochainCohomologyMap_isIso F (gradedPieceMap R.ι p) n
  apply Iso.ext
  apply (cancel_mono (cochainCohomologyMap F (gradedPieceMap R.ι p) n)).1
  rw [P.gradedPiece_normalization, Q.gradedPiece_normalization]

/-- Normalization rules out a sign change in the abutment comparison. -/
theorem underlyingIso_unique {K : FilteredComplex A} {R : KInjectiveResolution K}
    (P Q : Comparison F R) (n : ℤ) : P.underlyingIso n = Q.underlyingIso n := by
  letI := R.quasiIso
  letI := cochainCohomologyMap_isIso F (underlyingMap R.ι) n
  apply Iso.ext
  apply (cancel_mono (cochainCohomologyMap F (underlyingMap R.ι) n)).1
  rw [P.underlying_normalization, Q.underlying_normalization]

section OfResolution

set_option backward.isDefEq.respectTransparency false

variable [IsGrothendieckAbelian.{w} A]

/-- Evaluate on a specified K-injective resolution and reverse its actual localized comparison.
Every inverse is justified by a proved inversion theorem. -/
noncomputable def evaluatedResolutionIso {C I : CochainComplex A ℤ} (j : C ⟶ I)
    [QuasiIso j] [I.IsKInjective] (n : ℤ) :
    ((F.mapHomologicalComplex (up ℤ)).obj I).homology n ≅ cochainCohomology F C n := by
  letI := cochainUnitHomology_isIso F I n
  letI := cochainCohomologyMap_isIso F j n
  exact asIso (cochainUnitHomology F I n) ≪≫ (asIso (cochainCohomologyMap F j n)).symm

/-- The evaluated-resolution identification is normalized by the actual derived unit. -/
@[reassoc (attr := simp)]
theorem evaluatedResolutionIso_normalization {C I : CochainComplex A ℤ} (j : C ⟶ I)
    [QuasiIso j] [I.IsKInjective] (n : ℤ) :
    (evaluatedResolutionIso F j n).hom ≫ cochainCohomologyMap F j n =
      cochainUnitHomology F I n := by
  letI := cochainCohomologyMap_isIso F j n
  change (cochainUnitHomology F I n ≫ inv (cochainCohomologyMap F j n)) ≫
    cochainCohomologyMap F j n = _
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Canonical normalized comparisons from a filtered resolution over a Grothendieck source.
The three views use the actual evaluated complexes, their split-cokernel comparisons, and the
actual total-derived unit; no comparison is selected from `Comparison.nonempty`. -/
noncomputable def ofResolution {K : FilteredComplex A} (R : KInjectiveResolution K) :
    Comparison F R := by
  letI := R.termwiseInjective
  letI := R.kInjective
  letI := R.quasiIso
  letI (p : ℤ) := IsQuasiIso.gradedPiece R.ι p
  letI (p : ℤ) := IsKInjective.gradedPiece R.complex p
  let P (p n : ℤ) := (HomologicalComplex.homologyFunctor B (up ℤ) n).mapIso
    (stageEvaluationIso F R.complex p) ≪≫ evaluatedResolutionIso F (stageMap R.ι p) n
  let Q (p n : ℤ) := (HomologicalComplex.homologyFunctor B (up ℤ) n).mapIso
    (gradedPieceEvaluationIso F R.complex p) ≪≫
      evaluatedResolutionIso F (gradedPieceMap R.ι p) n
  let U (n : ℤ) := evaluatedResolutionIso F (underlyingMap R.ι) n
  have hP (p n : ℤ) : (P p n).hom ≫ cochainCohomologyMap F (stageMap R.ι p) n =
      HomologicalComplex.homologyMap (stageEvaluation F R.complex p) n ≫
        cochainUnitHomology F (R.complex.stage p) n := by
    change (HomologicalComplex.homologyMap (stageEvaluation F R.complex p) n ≫
      (evaluatedResolutionIso F (stageMap R.ι p) n).hom) ≫ _ = _
    rw [Category.assoc, evaluatedResolutionIso_normalization]
  have hQ (p n : ℤ) : (Q p n).hom ≫ cochainCohomologyMap F (gradedPieceMap R.ι p) n =
      HomologicalComplex.homologyMap (gradedPieceEvaluation F R.complex p) n ≫
        cochainUnitHomology F (R.complex.gradedPiece p) n := by
    change (HomologicalComplex.homologyMap (gradedPieceEvaluationIso F R.complex p).hom n ≫
      (evaluatedResolutionIso F (gradedPieceMap R.ι p) n).hom) ≫ _ = _
    rw [gradedPieceEvaluationIso_hom, Category.assoc, evaluatedResolutionIso_normalization]
  refine { stageIso := P, gradedPieceIso := Q, underlyingIso := U
           stage_normalization := hP, gradedPiece_normalization := hQ
           underlying_normalization := fun n => evaluatedResolutionIso_normalization F _ n
           stageInclusionSq := ?_ }
  intro p n
  refine ⟨naturality_of_normalization F (stageMap R.ι p) (underlyingMap R.ι)
    (K.stageInclusion p) (R.complex.stageInclusion p)
    (stageMap_comp_stageInclusion R.ι p)
    ((model F R).stageInclusion p) (stageEvaluation F R.complex p) (𝟙 _) ?_
    n (P p n) (U n) (hP p n) ?_⟩
  · simpa only [Category.comp_id] using (stageEvaluation_stageInclusion F R.complex p).symm
  · simpa only [HomologicalComplex.homologyMap_id, Category.id_comp] using
      (evaluatedResolutionIso_normalization F (underlyingMap R.ι) n)

end OfResolution

end Model.Comparison

namespace Model.Comparison.IsCompatible

/-- Naturality of a compatible model comparison on a filtration stage. -/
@[reassoc, stacks 0BKK "stage naturality of filtered right-derived model comparisons"]
theorem stage_naturality
    {K L : FilteredComplex A} {f : K ⟶ L}
    {R : KInjectiveResolution K} {S : KInjectiveResolution L}
    {m : KInjectiveResolution.Map f R S} {P : Comparison F R}
    {Q : Comparison F S} (h : IsCompatible F m P Q) (p n : ℤ) :
    HomologicalComplex.homologyMap
          (FilteredComplex.stageMap (modelMap F m) p) n ≫
        (Q.stageIso p n).hom =
      (P.stageIso p n).hom ≫
        cochainCohomologyMap F (FilteredComplex.stageMap f p) n := by
  exact (h.stageSq p n).w

/-- Naturality of the inverse compatible model comparison on a filtration stage. -/
@[reassoc, stacks 0BKK "inverse stage naturality of filtered right-derived model comparisons"]
theorem stage_inv_naturality
    {K L : FilteredComplex A} {f : K ⟶ L}
    {R : KInjectiveResolution K} {S : KInjectiveResolution L}
    {m : KInjectiveResolution.Map f R S} {P : Comparison F R}
    {Q : Comparison F S} (h : IsCompatible F m P Q) (p n : ℤ) :
    cochainCohomologyMap F (FilteredComplex.stageMap f p) n ≫
        (Q.stageIso p n).inv =
      (P.stageIso p n).inv ≫
        HomologicalComplex.homologyMap
          (FilteredComplex.stageMap (modelMap F m) p) n := by
  apply (cancel_epi (P.stageIso p n).hom).1
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using
    congrArg (fun a => a ≫ (Q.stageIso p n).inv) (h.stageSq p n).w.symm

/-- Naturality of a compatible model comparison on a graded piece. -/
@[reassoc, stacks 0BKK "graded-piece naturality of filtered right-derived model comparisons"]
theorem gradedPiece_naturality
    {K L : FilteredComplex A} {f : K ⟶ L}
    {R : KInjectiveResolution K} {S : KInjectiveResolution L}
    {m : KInjectiveResolution.Map f R S} {P : Comparison F R}
    {Q : Comparison F S} (h : IsCompatible F m P Q) (p n : ℤ) :
    HomologicalComplex.homologyMap
          (FilteredComplex.gradedPieceMap (modelMap F m) p) n ≫
        (Q.gradedPieceIso p n).hom =
      (P.gradedPieceIso p n).hom ≫
        cochainCohomologyMap F (FilteredComplex.gradedPieceMap f p) n := by
  exact (h.gradedPieceSq p n).w

/-- Naturality of the inverse compatible model comparison on a graded piece. -/
@[reassoc, stacks 0BKK
  "inverse graded-piece naturality of filtered right-derived model comparisons"]
theorem gradedPiece_inv_naturality
    {K L : FilteredComplex A} {f : K ⟶ L}
    {R : KInjectiveResolution K} {S : KInjectiveResolution L}
    {m : KInjectiveResolution.Map f R S} {P : Comparison F R}
    {Q : Comparison F S} (h : IsCompatible F m P Q) (p n : ℤ) :
    cochainCohomologyMap F (FilteredComplex.gradedPieceMap f p) n ≫
        (Q.gradedPieceIso p n).inv =
      (P.gradedPieceIso p n).inv ≫
        HomologicalComplex.homologyMap
          (FilteredComplex.gradedPieceMap (modelMap F m) p) n := by
  apply (cancel_epi (P.gradedPieceIso p n).hom).1
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using
    congrArg (fun a => a ≫ (Q.gradedPieceIso p n).inv) (h.gradedPieceSq p n).w.symm

/-- Naturality of a compatible model comparison on underlying complexes. -/
@[reassoc, stacks 0BKK "underlying naturality of filtered right-derived model comparisons"]
theorem underlying_naturality
    {K L : FilteredComplex A} {f : K ⟶ L}
    {R : KInjectiveResolution K} {S : KInjectiveResolution L}
    {m : KInjectiveResolution.Map f R S} {P : Comparison F R}
    {Q : Comparison F S} (h : IsCompatible F m P Q) (n : ℤ) :
    HomologicalComplex.homologyMap
          (FilteredComplex.underlyingMap (modelMap F m)) n ≫
        (Q.underlyingIso n).hom =
      (P.underlyingIso n).hom ≫
        cochainCohomologyMap F (FilteredComplex.underlyingMap f) n := by
  exact (h.underlyingSq n).w

/-- Naturality of the inverse compatible model comparison on underlying complexes. -/
@[reassoc, stacks 0BKK
  "inverse underlying naturality of filtered right-derived model comparisons"]
theorem underlying_inv_naturality
    {K L : FilteredComplex A} {f : K ⟶ L}
    {R : KInjectiveResolution K} {S : KInjectiveResolution L}
    {m : KInjectiveResolution.Map f R S} {P : Comparison F R}
    {Q : Comparison F S} (h : IsCompatible F m P Q) (n : ℤ) :
    cochainCohomologyMap F (FilteredComplex.underlyingMap f) n ≫
        (Q.underlyingIso n).inv =
      (P.underlyingIso n).inv ≫
        HomologicalComplex.homologyMap
          (FilteredComplex.underlyingMap (modelMap F m)) n := by
  apply (cancel_epi (P.underlyingIso n).hom).1
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using
    congrArg (fun a => a ≫ (Q.underlyingIso n).inv) (h.underlyingSq n).w.symm

/-- Solving the stage comparison square for the filtered-model homology map. -/
@[reassoc, stacks 0BKK "inverse stage naturality of filtered right-derived model comparisons"]
theorem stage_naturality_inv
    {K L : FilteredComplex A} {f : K ⟶ L}
    {R : KInjectiveResolution K} {S : KInjectiveResolution L}
    {m : KInjectiveResolution.Map f R S} {P : Comparison F R}
    {Q : Comparison F S} (h : IsCompatible F m P Q) (p n : ℤ) :
    (P.stageIso p n).hom ≫
        cochainCohomologyMap F (FilteredComplex.stageMap f p) n ≫
        (Q.stageIso p n).inv =
      HomologicalComplex.homologyMap
        (FilteredComplex.stageMap (modelMap F m) p) n := by
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    (congrArg (fun a => a ≫ (Q.stageIso p n).inv) (h.stageSq p n).w).symm

/-- Solving the underlying comparison square for the filtered-model homology map. -/
@[reassoc, stacks 0BKK
  "inverse underlying naturality of filtered right-derived model comparisons"]
theorem underlying_naturality_inv
    {K L : FilteredComplex A} {f : K ⟶ L}
    {R : KInjectiveResolution K} {S : KInjectiveResolution L}
    {m : KInjectiveResolution.Map f R S} {P : Comparison F R}
    {Q : Comparison F S} (h : IsCompatible F m P Q) (n : ℤ) :
    (P.underlyingIso n).hom ≫
        cochainCohomologyMap F (FilteredComplex.underlyingMap f) n ≫
        (Q.underlyingIso n).inv =
      HomologicalComplex.homologyMap
        (FilteredComplex.underlyingMap (modelMap F m)) n := by
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    (congrArg (fun a => a ≫ (Q.underlyingIso n).inv) (h.underlyingSq n).w).symm

/-- Solving the graded-piece comparison square for the filtered-model homology map. -/
@[reassoc, stacks 0BKK "inverse graded-piece naturality of filtered right-derived model comparisons"]
theorem gradedPiece_naturality_inv
    {K L : FilteredComplex A} {f : K ⟶ L}
    {R : KInjectiveResolution K} {S : KInjectiveResolution L}
    {m : KInjectiveResolution.Map f R S} {P : Comparison F R}
    {Q : Comparison F S} (h : IsCompatible F m P Q) (p n : ℤ) :
    (P.gradedPieceIso p n).hom ≫
        cochainCohomologyMap F (FilteredComplex.gradedPieceMap f p) n ≫
        (Q.gradedPieceIso p n).inv =
      HomologicalComplex.homologyMap
        (FilteredComplex.gradedPieceMap (modelMap F m) p) n := by
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    (congrArg (fun a => a ≫ (Q.gradedPieceIso p n).inv) (h.gradedPieceSq p n).w).symm

/-- Conjugating the filtered-model stage homology map by the inverse comparison recovers the
cohomology map of the original stage. -/
@[reassoc, stacks 0BKK "target-map computation for filtered right-derived stages"]
theorem stage_target_map
    {K L : FilteredComplex A} {f : K ⟶ L}
    {R : KInjectiveResolution K} {S : KInjectiveResolution L}
    {m : KInjectiveResolution.Map f R S} {P : Comparison F R}
    {Q : Comparison F S} (h : IsCompatible F m P Q) (p n : ℤ) :
    (P.stageIso p n).inv ≫
        HomologicalComplex.homologyMap
          (FilteredComplex.stageMap (modelMap F m) p) n ≫
      (Q.stageIso p n).hom =
    cochainCohomologyMap F (FilteredComplex.stageMap f p) n := by
  rw [(h.stageSq p n).w, Iso.inv_hom_id_assoc]

/-- Conjugating the filtered-model graded-piece homology map by the inverse comparison recovers
the cohomology map of the original graded piece. -/
@[reassoc, stacks 0BKK "target-map computation for filtered right-derived graded pieces"]
theorem gradedPiece_target_map
    {K L : FilteredComplex A} {f : K ⟶ L}
    {R : KInjectiveResolution K} {S : KInjectiveResolution L}
    {m : KInjectiveResolution.Map f R S} {P : Comparison F R}
    {Q : Comparison F S} (h : IsCompatible F m P Q) (p n : ℤ) :
    (P.gradedPieceIso p n).inv ≫
        HomologicalComplex.homologyMap
          (FilteredComplex.gradedPieceMap (modelMap F m) p) n ≫
      (Q.gradedPieceIso p n).hom =
    cochainCohomologyMap F (FilteredComplex.gradedPieceMap f p) n := by
  rw [(h.gradedPieceSq p n).w, Iso.inv_hom_id_assoc]

/-- Conjugating the filtered-model underlying homology map by the inverse comparison recovers the
cohomology map of the original underlying complex. -/
@[reassoc, stacks 0BKK "target-map computation for filtered right-derived underlying complexes"]
theorem underlying_target_map
    {K L : FilteredComplex A} {f : K ⟶ L}
    {R : KInjectiveResolution K} {S : KInjectiveResolution L}
    {m : KInjectiveResolution.Map f R S} {P : Comparison F R}
    {Q : Comparison F S} (h : IsCompatible F m P Q) (n : ℤ) :
    (P.underlyingIso n).inv ≫
        HomologicalComplex.homologyMap
          (FilteredComplex.underlyingMap (modelMap F m)) n ≫
      (Q.underlyingIso n).hom =
    cochainCohomologyMap F (FilteredComplex.underlyingMap f) n := by
  rw [(h.underlyingSq n).w, Iso.inv_hom_id_assoc]

end Model.Comparison.IsCompatible

end CategoryTheory.FilteredComplex.RightDerived
