module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.Coefficients
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CupProduct
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Kunneth.Complex
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Construction
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Realization.OfResolution
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.RelativeFiltration
public import ReasLib.CategoryTheory.Filtration.ZeroObject
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.TwoStep

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory ComplexShape
open AlgebraicGeometry.Scheme.Modules.Kunneth
open AlgebraicGeometry.Scheme.DeRham
open CategoryTheory.FilteredComplex
open CategoryTheory.FilteredComplex.RightDerived
open CategoryTheory.FilteredComplex.ExplicitSpectralSequence
open RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

/-- The coefficient-site morphism for restriction of scalars along a map to the base. -/
noncomputable abbrev scalarRestrictionHom {Y S : Scheme.{u}} (b : Y ⟶ S) :=
  RingedSpace.DeRham.baseChangeHom
    (((CommSq.mk rfl : CommSq (𝟙 Y) (𝟙 Y) b b)).map
      (Scheme.forgetToLocallyRingedSpace ⋙
        LocallyRingedSpace.forgetToSheafedSpace))

/-- The coefficient-site direct-image morphism attached to a commutative triangle. -/
noncomputable abbrev relativePushforwardHom {X Y S : Scheme.{u}}
    {f : X ⟶ Y} {a : X ⟶ S} {b : Y ⟶ S}
    (sq : CommSq f a b (𝟙 S)) :=
  RingedSpace.DeRham.baseChangeHom
    (sq.map
      (Scheme.forgetToLocallyRingedSpace ⋙
        LocallyRingedSpace.forgetToSheafedSpace))

/-!  The filtered direct image is built from an *explicit* filtered K-injective resolution.
     In particular, this interface does not select a resolution from
     `KInjectiveResolution.nonempty` (whose theorem is intentionally only a proposition). -/

namespace RelativeFilteredPushforward

variable {X Y S : Scheme.{u}}

open CategoryTheory.Limits

/-- Evaluation of a geometric stage inclusion is a monomorphism. -/
theorem inputStageInclusion_mono (f : X ⟶ Y) (b : Y ⟶ S) (k n : ℕ) :
    Mono ((RingedSpace.DeRham.RelativeFiltration.stageInclusion
      f.toLRSHom.toShHom b.toLRSHom.toShHom k).f n) := by
  letI : Mono (RingedSpace.DeRham.RelativeFiltration.stageInclusion
      f.toLRSHom.toShHom b.toLRSHom.toShHom k) := by
    dsimp [RingedSpace.DeRham.RelativeFiltration.stageInclusion]
    infer_instance
  infer_instance

attribute [local instance] inputStageInclusion_mono

/-- The full base-wedge image, evaluated in degree `n`. Integer cutoffs at most zero
all use the empty base wedge. -/
noncomputable def inputStage (f : X ⟶ Y) (b : Y ⟶ S) (p : ℤ) (n : ℕ) :
    Subobject ((RingedSpace.DeRham.complex
      (f.toLRSHom.toShHom ≫ b.toLRSHom.toShHom)).X n) :=
  let ι := RingedSpace.DeRham.RelativeFiltration.stageInclusion
    f.toLRSHom.toShHom b.toLRSHom.toShHom p.toNat
  letI : Mono ι := by
    dsimp [ι, RingedSpace.DeRham.RelativeFiltration.stageInclusion]
    infer_instance
  letI : Mono (ι.f n) := inferInstance
  Subobject.mk (ι.f n)

/-- The degreewise images decrease with the number of base differentials. -/
theorem inputStage_antitone (f : X ⟶ Y) (b : Y ⟶ S) (n : ℕ) :
    Antitone (fun p => inputStage f b p n) := by
  intro p q hpq
  dsimp only [inputStage]
  apply Subobject.mk_le_mk_of_comm
    ((RingedSpace.DeRham.RelativeFiltration.stageMap
      f.toLRSHom.toShHom b.toLRSHom.toShHom (Int.toNat_le_toNat hpq)).f n)
  exact congrArg (fun h => h.f n)
    (RingedSpace.DeRham.RelativeFiltration.stageMap_inclusion
      f.toLRSHom.toShHom b.toLRSHom.toShHom (Int.toNat_le_toNat hpq))

/-- The image of a chain map is stable under the ambient differential. -/
theorem inputStage_preserves (f : X ⟶ Y) (b : Y ⟶ S) (p : ℤ) (i j : ℕ) :
    (inputStage f b p j).Factors
      ((inputStage f b p i).arrow ≫
        (RingedSpace.DeRham.complex
          (f.toLRSHom.toShHom ≫ b.toLRSHom.toShHom)).d i j) := by
  let ι := RingedSpace.DeRham.RelativeFiltration.stageInclusion
    f.toLRSHom.toShHom b.toLRSHom.toShHom p.toNat
  letI : Mono ι := by
    dsimp [ι, RingedSpace.DeRham.RelativeFiltration.stageInclusion]
    infer_instance
  letI : Mono (ι.f i) := inferInstance
  letI : Mono (ι.f j) := inferInstance
  apply (Subobject.factors_iff _ _).2
  refine ⟨(Subobject.underlyingIso (ι.f i)).hom ≫
    (RingedSpace.DeRham.RelativeFiltration.stageComplex
      f.toLRSHom.toShHom b.toLRSHom.toShHom p.toNat).d i j ≫
    (Subobject.underlyingIso (ι.f j)).inv, ?_⟩
  change ((Subobject.underlyingIso (ι.f i)).hom ≫ _ ≫
      (Subobject.underlyingIso (ι.f j)).inv) ≫ (Subobject.mk (ι.f j)).arrow =
    (Subobject.mk (ι.f i)).arrow ≫ _
  simp only [Category.assoc, Subobject.underlyingIso_arrow]
  rw [← ι.comm i j]
  rw [← Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]

/-- The actual relative wedge image filtration before extension by zero. -/
noncomputable def inputFilteredNat (f : X ⟶ Y) (b : Y ⟶ S) :
    CochainComplex
      (DecreasingFilteredObject (RingedSpace.DeRham.Modules
        (f.toLRSHom.toShHom ≫ b.toLRSHom.toShHom))) ℕ where
  X n :=
    { obj := (RingedSpace.DeRham.complex
        (f.toLRSHom.toShHom ≫ b.toLRSHom.toShHom)).X n
      filtration :=
        { toFun := fun p => inputStage f b p n
          monotone' := fun _ _ h => inputStage_antitone f b n h } }
  d i j :=
    { hom := (RingedSpace.DeRham.complex
        (f.toLRSHom.toShHom ≫ b.toLRSHom.toShHom)).d i j
      preserves := fun p => inputStage_preserves f b p i j }
  shape := fun i j h => DecreasingFilteredObject.forget.map_injective
    ((RingedSpace.DeRham.complex
      (f.toLRSHom.toShHom ≫ b.toLRSHom.toShHom)).shape i j h)
  d_comp_d' := fun i j k h h' => DecreasingFilteredObject.forget.map_injective
    ((RingedSpace.DeRham.complex
      (f.toLRSHom.toShHom ≫ b.toLRSHom.toShHom)).d_comp_d' i j k h h')

/-- The ambient terms are the original de Rham terms. -/
@[simp]
theorem inputFilteredNat_obj (f : X ⟶ Y) (b : Y ⟶ S) (n : ℕ) :
    ((inputFilteredNat f b).X n).obj =
      (RingedSpace.DeRham.complex
        (f.toLRSHom.toShHom ≫ b.toLRSHom.toShHom)).X n := rfl

/-- Each filtration subobject is precisely the evaluated full wedge image. -/
@[simp]
theorem inputFilteredNat_filtration (f : X ⟶ Y) (b : Y ⟶ S) (n : ℕ) (p : ℤ) :
    ((inputFilteredNat f b).X n).filtration p = inputStage f b p n := rfl

/-- The full relative wedge image filtration extended from `ℕ` to `ℤ`. -/
noncomputable abbrev inputFiltered (f : X ⟶ Y) (b : Y ⟶ S) :
    FilteredComplex (RingedSpace.DeRham.Modules
      (f.toLRSHom.toShHom ≫ b.toLRSHom.toShHom)) :=
  (inputFilteredNat f b).extend embeddingUpNat

/-- Forgetting the geometric filtration recovers the usual extended de Rham complex.
The comparison is the canonical extension/change-of-coefficients comparison. -/
noncomputable def inputUnderlyingIso (f : X ⟶ Y) (b : Y ⟶ S) :
    (inputFiltered f b).underlying ≅
      (RingedSpace.DeRham.complex
        (f.toLRSHom.toShHom ≫ b.toLRSHom.toShHom)).extend embeddingUpNat :=
  embeddingUpNat.mapAppIso DecreasingFilteredObject.forget (inputFilteredNat f b)

open RingedSpace.DeRham.RelativeFiltration in
/-- Before extension by zero, each stage is the very wedge-image subcomplex.
The components are the canonical identifications of a monomorphism's source
with the underlying object of its subobject. -/
noncomputable def inputStageNatIso (f : X ⟶ Y) (b : Y ⟶ S) (p : ℤ) :
    HomologicalComplex.Filtered.Stage.complex (inputFilteredNat f b) p ≅
      stageComplex f.toLRSHom.toShHom b.toLRSHom.toShHom p.toNat := by
  let ι := stageInclusion f.toLRSHom.toShHom b.toLRSHom.toShHom p.toNat
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => Subobject.underlyingIso (ι.f n)) ?_
  intro i j hij
  apply (cancel_mono (ι.f j)).1
  simp only [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
  rw [← ι.comm i j, ← Category.assoc,
    Subobject.underlyingIso_hom_comp_eq_mk]
  exact (DecreasingFilteredObject.Hom.stageMap_arrow
    ((inputFilteredNat f b).d i j) p).symm

open RingedSpace.DeRham.RelativeFiltration in
/-- Stage identifications preserve the inclusions into the original complex. -/
@[simp, reassoc]
theorem inputStageNatIso_inclusion (f : X ⟶ Y) (b : Y ⟶ S) (p : ℤ) :
    (inputStageNatIso f b p).hom ≫
        stageInclusion f.toLRSHom.toShHom b.toLRSHom.toShHom p.toNat =
      HomologicalComplex.Filtered.Stage.inclusion (inputFilteredNat f b) p := by
  apply HomologicalComplex.hom_ext
  intro n
  exact Subobject.underlyingIso_hom_comp_eq_mk _

open RingedSpace.DeRham.RelativeFiltration in
/-- The identification of stages preserves all transition maps, not only their objects. -/
@[reassoc]
theorem inputStageNatIso_comparison (f : X ⟶ Y) (b : Y ⟶ S)
    {p q : ℤ} (hpq : p ≤ q) :
    HomologicalComplex.Filtered.Stage.comparison (inputFilteredNat f b) hpq ≫
        (inputStageNatIso f b p).hom =
      (inputStageNatIso f b q).hom ≫
        stageMap f.toLRSHom.toShHom b.toLRSHom.toShHom (Int.toNat_le_toNat hpq) := by
  letI : Mono (stageInclusion f.toLRSHom.toShHom b.toLRSHom.toShHom p.toNat) :=
    inferInstanceAs (Mono (RingedSpace.DeRham.RelativeFiltration.stage
      f.toLRSHom.toShHom b.toLRSHom.toShHom p.toNat).arrow)
  apply (cancel_mono
    (stageInclusion f.toLRSHom.toShHom b.toLRSHom.toShHom p.toNat)).1
  simp only [Category.assoc, inputStageNatIso_inclusion, stageMap_inclusion]
  apply HomologicalComplex.hom_ext
  intro n
  exact IndexedFiltration.inclusion_arrow _ hpq

open RingedSpace.DeRham.RelativeFiltration in
/-- Extension by zero preserves the specified geometric stage identification. -/
noncomputable def inputStageIso (f : X ⟶ Y) (b : Y ⟶ S) (p : ℤ) :
    (inputFiltered f b).stage p ≅
      (stageComplex f.toLRSHom.toShHom b.toLRSHom.toShHom p.toNat).extend embeddingUpNat :=
  embeddingUpNat.mapAppIso (DecreasingFilteredObject.Stage.functor p)
      (inputFilteredNat f b) ≪≫
    (embeddingUpNat.extendFunctor _).mapIso (inputStageNatIso f b p)

open RingedSpace.DeRham.RelativeFiltration in
/-- Before extension, the graded piece is the cokernel of the geometric stage step. -/
noncomputable def inputGradedPieceNatIso (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    HomologicalComplex.Filtered.gradedPiece (inputFilteredNat f b) (k : ℤ) ≅
      gradedPiece f.toLRSHom.toShHom b.toLRSHom.toShHom k :=
  HomologicalComplex.Filtered.TwoStep.GradedPiece.cokernelIso
      (inputFilteredNat f b) (k : ℤ) ≪≫
    cokernel.mapIso _ _ (inputStageNatIso f b ((k : ℤ) + 1))
      (inputStageNatIso f b (k : ℤ))
      (inputStageNatIso_comparison f b (show (k : ℤ) ≤ (k : ℤ) + 1 by omega))

open RingedSpace.DeRham.RelativeFiltration in
/-- The cokernel comparison is induced by the specified stage map on representatives. -/
@[reassoc]
theorem inputGradedPieceNatIso_projection (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    cokernel.π (HomologicalComplex.Filtered.Stage.comparison
        (inputFilteredNat f b) (show (k : ℤ) ≤ (k : ℤ) + 1 by omega)) ≫
      (HomologicalComplex.Filtered.TwoStep.GradedPiece.cokernelIso
        (inputFilteredNat f b) (k : ℤ)).inv ≫
      (inputGradedPieceNatIso f b k).hom =
    (inputStageNatIso f b (k : ℤ)).hom ≫
      cokernel.π (stageStep f.toLRSHom.toShHom b.toLRSHom.toShHom k) := by
  simp [inputGradedPieceNatIso]

open RingedSpace.DeRham.RelativeFiltration in
/-- The graded piece of the actual integer-indexed input is the extension of the
quotient of the two consecutive geometric wedge images. -/
noncomputable def inputGradedPieceIso (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    (inputFiltered f b).gradedPiece (k : ℤ) ≅
      (gradedPiece f.toLRSHom.toShHom b.toLRSHom.toShHom k).extend embeddingUpNat :=
  embeddingUpNat.mapAppIso
      (DecreasingFilteredObject.associatedGradedFunctor ⋙ GradedObject.eval (k : ℤ))
      (inputFilteredNat f b) ≪≫
    (embeddingUpNat.extendFunctor _).mapIso (inputGradedPieceNatIso f b k)

/-- The coefficient direct image for the canonical composite triangle. -/
noncomputable abbrev pushforward (f : X ⟶ Y) (b : Y ⟶ S) :=
  RingedSite.Hom.modulePushforward.{u}
    (relativePushforwardHom (CommSq.mk (by simp) : CommSq f (f ≫ b) b (𝟙 S)))

/-- Apply direct image to a specified resolution of the full geometric filtration. -/
noncomputable abbrev filteredPushforward (f : X ⟶ Y) (b : Y ⟶ S)
    (R : KInjectiveResolution (inputFiltered f b)) :
    FilteredComplex (RingedSpace.DeRham.Modules b.toLRSHom.toShHom) :=
  ((DecreasingFilteredObject.mapFunctor (pushforward f b)).mapHomologicalComplex (up ℤ)).obj R.complex

end RelativeFilteredPushforward

end AlgebraicGeometry.Scheme.DeRham
