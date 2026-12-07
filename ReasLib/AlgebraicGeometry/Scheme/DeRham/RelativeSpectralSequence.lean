module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.RelativeFilteredPushforward
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.RelativeGradedComparison
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.RelativeProjectionFormula

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.Coefficients
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.RelativeCupProduct
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape
open DerivedCategory.DerivedTensor
open DerivedCategory.DerivedTensor.Bifunctor
open FilteredComplex.Cohomology.Convergence
open SheafOfModules.RingedSite RingedSite.Hom
open AlgebraicGeometry.Scheme.Modules.Kunneth
open AlgebraicGeometry.Scheme.RelativeCupProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

/-- The sheaf `Ω^p_{Y/S}`, concentrated in degree zero and regarded as a derived
`𝒪_Y`-module through the identity coefficient site. -/
noncomputable abbrev formDerived {Y S : Scheme.{u}} (b : Y ⟶ S) (p : ℕ) :
    CoefficientDerived (𝟙 Y) :=
  (@DerivedCategory.singleFunctor
    (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
    (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
      (coefficientSite (𝟙 Y))) 0).obj
      ((restrictionAlong
        (Hom.FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))).obj
          (RingedSpace.DeRham.form b.toLRSHom.toShHom p))

/-- The `E₁`-page term
`H^q(Ω^p_{Y/S} ⊗ᴸ_{𝒪_Y} Rf_* Ω^•_{X/Y})`, restricted to `b⁻¹𝒪_S`. -/
noncomputable abbrev relativePageOneTerm {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) (q : ℤ)
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u}
        (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hTensor : @Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y)))
      _ _ _ _ _ _ _] :
    RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b) :=
  (@DerivedCategory.homologyFunctor
    (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) _ _
    (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
      (coefficientSite b)) q).obj
      ((@modulePushforwardDerived.{u, u, u, u, u, u}
          _ _ (scalarRestrictionHom b) inferInstance inferInstance hRestr).obj
        (((@coefficientDerivedTensor _ _ (𝟙 Y) hTensor).obj (formDerived b p)).obj
          ((@modulePushforwardDerived.{u, u, u, u, u, u}
              _ _ (DerivedPushforward.pushforwardHom f) inferInstance inferInstance hPush).obj
            (DerivedPushforward.derivedComplex f))))

/-- The specified derived tensor object whose degree-`q` homology is the first-page term. -/
noncomputable abbrev relativePageOneDerivedTerm {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ)
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u}
        (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hTensor : @Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y)))
      _ _ _ _ _ _ _] : CoefficientDerived b :=
  (@modulePushforwardDerived.{u, u, u, u, u, u}
          _ _ (scalarRestrictionHom b) inferInstance inferInstance hRestr).obj
        (((@coefficientDerivedTensor _ _ (𝟙 Y) hTensor).obj (formDerived b p)).obj
          ((@modulePushforwardDerived.{u, u, u, u, u, u}
              _ _ (DerivedPushforward.pushforwardHom f) inferInstance inferInstance hPush).obj
            (DerivedPushforward.derivedComplex f)))

/-- Negative shift cancels the form degree in total cohomological degree `p + q`. -/
noncomputable def relativePageOneShiftIso {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) (q : ℤ)
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u}
        (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hTensor : @Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y)))
      _ _ _ _ _ _ _] :
    (@DerivedCategory.homologyFunctor
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite b)) ((p : ℤ) + q)).obj
      ((relativePageOneDerivedTerm f b p)⟦-(p : ℤ)⟧) ≅ relativePageOneTerm f b p q :=
  ((@DerivedCategory.homologyFunctor
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite b)) 0).shiftIso (-(p : ℤ)) ((p : ℤ) + q) q
      (by omega)).app (relativePageOneDerivedTerm f b p)

/-- The shift map is the standard homology shift sequence, with no geometric choices. -/
theorem relativePageOneShiftIso_hom {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) (q : ℤ)
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u}
        (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hTensor : @Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y)))
      _ _ _ _ _ _ _] :
    (relativePageOneShiftIso f b p q).hom =
      ((@DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) _ _
        (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
          (coefficientSite b)) 0).shiftIso (-(p : ℤ)) ((p : ℤ) + q) q
        (by omega)).hom.app (relativePageOneDerivedTerm f b p) := rfl

/-- The degree-`n` derived direct image `R^n f_* Ω^•_{X/S}`, viewed as a
`b⁻¹𝒪_S`-module on `Y`. -/
noncomputable abbrev relativeAbutment {X Y S : Scheme.{u}}
    {f : X ⟶ Y} {a : X ⟶ S} {b : Y ⟶ S}
    (sq : CommSq f a b (𝟙 S)) (n : ℤ)
    [hRelative : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (relativePushforwardHom sq))
      (ModuleQis.{u, u, u, u} (coefficientSite a))] :
    RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b) :=
  (@DerivedCategory.homologyFunctor
    (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) _ _
    (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
      (coefficientSite b)) n).obj
      ((@modulePushforwardDerived.{u, u, u, u, u, u}
          _ _ (relativePushforwardHom sq) inferInstance inferInstance hRelative).obj
        (DerivedPushforward.derivedComplex a))

namespace RelativeSpectralSequence

export AlgebraicGeometry.Scheme.DeRham
  (relativePageOneDerivedTerm relativePageOneShiftIso relativePageOneShiftIso_hom)

variable {X Y S : Scheme.{u}}

/-- The actual associated spectral sequence of the geometrically filtered direct image. -/
noncomputable abbrev wedgeAssociation (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b)) :=
  FilteredComplex.ExplicitSpectralSequence.associatedFromZero
    (RelativeFilteredPushforward.filteredPushforward f b R)

/-- The sequence retains the canonical subquotient association. -/
noncomputable abbrev sequence (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b)) :=
  (wedgeAssociation f b R).sequence

/-- Association is with the filtered direct image of this very resolution. -/
theorem wedge_isAssociated (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b)) :
    (RelativeFilteredPushforward.filteredPushforward f b R).IsAssociated
      (sequence f b R) :=
  ⟨(wedgeAssociation f b R).association⟩

/-- Finite term filtrations on the actual direct-image model imply boundedness.
Finiteness is a hypothesis on this model, not merely on the unresolved input:
an arbitrary filtered K-injective resolution need not have finite term filtrations. -/
theorem wedge_isBounded (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b))
    (hfinite : (RelativeFilteredPushforward.filteredPushforward f b R).HasFiniteFiltrations) :
    (sequence f b R).IsBounded :=
  FilteredComplex.HasFiniteFiltrations.Convergence.isBounded_of_associated
    hfinite (wedge_isAssociated f b R)

/-- Under the same finite-filtration condition, the specified sequence converges
to the homology of the specified filtered direct image. -/
theorem wedge_converges (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b))
    (hfinite : (RelativeFilteredPushforward.filteredPushforward f b R).HasFiniteFiltrations) :
    Converges (RelativeFilteredPushforward.filteredPushforward f b R) (sequence f b R) :=
  FilteredComplex.HasFiniteFiltrations.Convergence.converges
    hfinite (wedge_isAssociated f b R)


/-- The first-page comparison to the actual graded piece of the filtered direct image.
The projection-formula continuation is `wedgeRelativePageOneIso`. -/
noncomputable abbrev wedgePageOneIso (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b)) (p q : ℤ) :=
  (wedgeAssociation f b R).association.pageOneIso p q


/-- The direct image is additive on the actual coefficient-module maps. -/
theorem wedgePushforward_additive (f : X ⟶ Y) (b : Y ⟶ S) :
    (RelativeFilteredPushforward.pushforward f b).Additive where
  map_add := by intros; rfl

attribute [local instance] wedgePushforward_additive

/-- The canonical right-derived realization retains the supplied geometric resolution
and the actual subquotient spectral sequence. No comparison is chosen from existence. -/
noncomputable def wedgeRealization (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b)) :=
  FilteredComplex.RightDerived.SpectralSequence.Realization.ofCanonicalResolution
    (RelativeFilteredPushforward.pushforward f b) R (wedgeAssociation f b R)

/-- The normalized first-page comparison to right-derived cohomology of the geometric
input graded piece, before the geometric projection-formula identification. -/
noncomputable abbrev wedgeDerivedPageOneIso (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b)) (p q : ℤ) :=
  (wedgeRealization f b R).pageOneIso p q

/-- The natural-number input stage is the actual wedge-image stage. -/
noncomputable abbrev inputNatStageIso (f : X ⟶ Y) (b : Y ⟶ S) (p : ℤ) :=
  RelativeFilteredPushforward.inputStageNatIso f b p

/-- Stage identifications respect the transition maps. -/
@[reassoc]
theorem inputNatStageIso_comparison (f : X ⟶ Y) (b : Y ⟶ S)
    {p q : ℤ} (hpq : p ≤ q) :
    HomologicalComplex.Filtered.Stage.comparison
        (RelativeFilteredPushforward.inputFilteredNat f b) hpq ≫
      (inputNatStageIso f b p).hom =
    (inputNatStageIso f b q).hom ≫
      RingedSpace.DeRham.RelativeFiltration.stageMap
        f.toLRSHom.toShHom b.toLRSHom.toShHom (Int.toNat_le_toNat hpq) :=
  RelativeFilteredPushforward.inputStageNatIso_comparison f b hpq

open CategoryTheory.Limits HomologicalComplex.Filtered in
/-- The projection from a stage onto its associated graded complex. -/
noncomputable def inputNatStageToGradedPiece (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) :
    Stage.complex (RelativeFilteredPushforward.inputFilteredNat f b) (p : ℤ) ⟶
      gradedPiece (RelativeFilteredPushforward.inputFilteredNat f b) (p : ℤ) :=
  cokernel.π (Stage.comparison (RelativeFilteredPushforward.inputFilteredNat f b)
      (show (p : ℤ) ≤ (p : ℤ) + 1 by omega)) ≫
    (TwoStep.GradedPiece.cokernelIso
      (RelativeFilteredPushforward.inputFilteredNat f b) (p : ℤ)).inv

open CategoryTheory.Limits HomologicalComplex.Filtered in
/-- On representatives this is the degreewise cokernel projection. -/
@[simp]
theorem inputNatStageToGradedPiece_f (f : X ⟶ Y) (b : Y ⟶ S) (p n : ℕ) :
    (inputNatStageToGradedPiece f b p).f n =
      cokernel.π (((RelativeFilteredPushforward.inputFilteredNat f b).X n).filtration.succInclusion
        (p : ℤ)) := by
  exact PreservesCokernel.π_iso_hom (HomologicalComplex.eval _ (up ℕ) n)
    (Stage.comparison (RelativeFilteredPushforward.inputFilteredNat f b)
      (show (p : ℤ) ≤ (p : ℤ) + 1 by omega))

open CategoryTheory.Limits HomologicalComplex.Filtered in
/-- The degreewise projection agrees with the categorical cokernel projection. -/
@[reassoc]
theorem inputNatStageToGradedPiece_cokernelIso_hom
    (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) :
    inputNatStageToGradedPiece f b p ≫
      (TwoStep.GradedPiece.cokernelIso
        (RelativeFilteredPushforward.inputFilteredNat f b) (p : ℤ)).hom =
    cokernel.π (Stage.comparison (RelativeFilteredPushforward.inputFilteredNat f b)
      (show (p : ℤ) ≤ (p : ℤ) + 1 by omega)) := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, inputNatStageToGradedPiece_f]
  exact (Iso.comp_inv_eq _).mpr
    (PreservesCokernel.π_iso_hom (HomologicalComplex.eval _ (up ℕ) n)
      (Stage.comparison (RelativeFilteredPushforward.inputFilteredNat f b)
        (show (p : ℤ) ≤ (p : ℤ) + 1 by omega))).symm

open CategoryTheory.Limits HomologicalComplex.Filtered in
/-- The successive-stage map is killed by the graded projection. -/
@[reassoc]
theorem inputNatStageToGradedPiece_condition (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) :
    Stage.comparison (RelativeFilteredPushforward.inputFilteredNat f b)
        (show (p : ℤ) ≤ (p : ℤ) + 1 by omega) ≫
      inputNatStageToGradedPiece f b p = 0 := by
  simp [inputNatStageToGradedPiece]

open CategoryTheory.Limits HomologicalComplex.Filtered in
/-- The actual graded quotient has the categorical cokernel universal property. -/
noncomputable def inputNatGradedPieceIsCokernel (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) :
    IsColimit (CokernelCofork.ofπ (inputNatStageToGradedPiece f b p)
      (inputNatStageToGradedPiece_condition f b p)) := by
  apply IsColimit.ofIsoColimit (cokernelIsCokernel _)
  exact Cofork.ext
    (TwoStep.GradedPiece.cokernelIso
      (RelativeFilteredPushforward.inputFilteredNat f b) (p : ℤ)).symm
    (by rfl)

/-- The geometric graded quotient, using the canonical owner's stage comparison. -/
noncomputable abbrev inputNatGradedPieceIso (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) :=
  RelativeFilteredPushforward.inputGradedPieceNatIso f b p

open CategoryTheory.Limits HomologicalComplex.Filtered in
/-- Computation of the geometric comparison on stage representatives. -/
@[reassoc]
theorem inputNatGradedPieceIso_projection (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) :
    inputNatStageToGradedPiece f b p ≫ (inputNatGradedPieceIso f b p).hom =
      (inputNatStageIso f b (p : ℤ)).hom ≫
        cokernel.π (RingedSpace.DeRham.RelativeFiltration.stageStep
          f.toLRSHom.toShHom b.toLRSHom.toShHom p) := by
  have hπ : inputNatStageToGradedPiece f b p =
      cokernel.π (Stage.comparison (RelativeFilteredPushforward.inputFilteredNat f b)
        (show (p : ℤ) ≤ (p : ℤ) + 1 by omega)) ≫
        (TwoStep.GradedPiece.cokernelIso
          (RelativeFilteredPushforward.inputFilteredNat f b) (p : ℤ)).inv := by
    rw [← inputNatStageToGradedPiece_cokernelIso_hom f b p]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  calc
    _ = _ := congrArg (fun t => t ≫ (inputNatGradedPieceIso f b p).hom) hπ
    _ = _ := by
      rw [Category.assoc]
      exact RelativeFilteredPushforward.inputGradedPieceNatIso_projection f b p

/-- Extension of the actual geometric graded quotient to integer degrees. -/
noncomputable abbrev inputGradedPieceIso (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) :=
  RelativeFilteredPushforward.inputGradedPieceIso f b p

/-- The geometric graded quotient of the chosen input complex. -/
noncomputable abbrev inputGeometricGradedPieceIso (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) :=
  inputGradedPieceIso f b p

/-- First-page comparison with the geometric graded quotient for this same resolution. -/
noncomputable def wedgeGeometricPageOneIso (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b)) (p : ℕ) (q : ℤ) :=
  wedgeDerivedPageOneIso f b R (p : ℤ) q ≪≫
    (Functor.RightDerived.Homotopy.cochainCohomologyFunctor
      (RelativeFilteredPushforward.pushforward f b) ((p : ℤ) + q)).mapIso
        (inputGeometricGradedPieceIso f b p)

/-- The first-page comparison uses the canonical geometric quotient map. -/
theorem wedgeGeometricPageOneIso_hom (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b)) (p : ℕ) (q : ℤ) :
    (wedgeGeometricPageOneIso f b R p q).hom =
      (wedgeDerivedPageOneIso f b R (p : ℤ) q).hom ≫
        (Functor.RightDerived.Homotopy.cochainCohomologyFunctor
          (RelativeFilteredPushforward.pushforward f b) ((p : ℤ) + q)).map
          (inputGeometricGradedPieceIso f b p).hom := rfl

/-- Identify the input graded piece with the specified inverse-image tensor complex.
The second factor in the composite reverses the canonical smooth wedge comparison. -/
noncomputable def wedgeInputGradedIso (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) [Smooth f] :
    (RelativeFilteredPushforward.inputFiltered f b).gradedPiece (p : ℤ) ≅
      (RelativeGradedComparison.inverseImageRelativeTensorComplex f b p).extend embeddingUpNat :=
  RelativeFilteredPushforward.inputGradedPieceIso f b p ≪≫
    (embeddingUpNat.extendFunctor _).mapIso
      (RelativeGradedComparison.gradedIso_of_smooth f b p inferInstance).symm

/-- In the original wedge direction, the comparison is exactly the extension
of `gradedComparison`, followed by the input's cokernel identification. -/
theorem wedgeInputGradedIso_inv (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) [Smooth f] :
    (wedgeInputGradedIso f b p).inv =
      (embeddingUpNat.extendFunctor _).map
        (RelativeGradedComparison.gradedComparison f b p) ≫
      (RelativeFilteredPushforward.inputGradedPieceIso f b p).inv := rfl

/-- The first page of this sequence, in the ordinary inverse-image tensor model.
The base form is in degree `p`, so total cohomological degree remains `p + q`.
The continuation `wedgeRelativePageOneIso` applies the specified derived projection
formula and negative-shift comparison to this graded identification. -/
noncomputable def wedgeInverseImagePageOneIso (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b)) (p : ℕ) (q : ℤ) [Smooth f] :
    ((sequence f b R).page 1 zero_le_one).X ((p : ℤ), q) ≅
      (Functor.RightDerived.Homotopy.cochainCohomologyFunctor
        (RelativeFilteredPushforward.pushforward f b) ((p : ℤ) + q)).obj
        ((RelativeGradedComparison.inverseImageRelativeTensorComplex f b p).extend embeddingUpNat) :=
  wedgeDerivedPageOneIso f b R (p : ℤ) q ≪≫
    (Functor.RightDerived.Homotopy.cochainCohomologyFunctor
      (RelativeFilteredPushforward.pushforward f b) ((p : ℤ) + q)).mapIso
      (wedgeInputGradedIso f b p)

/-- Computation of the inverse-image first-page map by the canonical two comparisons. -/
theorem wedgeInverseImagePageOneIso_hom (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b)) (p : ℕ) (q : ℤ) [Smooth f] :
    (wedgeInverseImagePageOneIso f b R p q).hom =
      (wedgeDerivedPageOneIso f b R (p : ℤ) q).hom ≫
        (Functor.RightDerived.Homotopy.cochainCohomologyFunctor
          (RelativeFilteredPushforward.pushforward f b) ((p : ℤ) + q)).map
          (wedgeInputGradedIso f b p).hom := rfl

section ProjectionSource

-- Pin the canonical coefficient-derived functors used by the projection formula.
attribute [local instance] SheafOfModules.RingedSite.moduleCategoryHasDerivedCategory
  CanonicalTensor.hasCoefficientDerivedTensor
  CanonicalTensor.coefficientPushforward_rightAdjoint
  CanonicalTensor.coefficientPullback_hasLeftDerived
  CanonicalTensor.coefficientPushforward_hasRightDerived
  CanonicalTensor.pushforwardCommShift

/-- The identity-coefficient presentation of a module in degree `p` is its
degree-zero derived object shifted by `-p`. Both arrows are canonical single-complex
comparisons; no projection-formula inverse is involved. -/
def coefficientPlacementIso {Y : Scheme.{u}} (G : Y.toRingedSpace.Modules) (p : ℕ) :=
  DerivedCategory.Qh.mapIso
    ((HomotopyCategory.quotient _ (up ℤ)).mapIso
      (embeddingUpNat.mapAppIso (RelativeProjectionFormula.identityCoefficients Y)
          ((HomologicalComplex.single Y.toRingedSpace.Modules (up ℕ) p).obj G) ≪≫
        (embeddingUpNat.extendFunctor _).mapIso
          ((HomologicalComplex.singleMapHomologicalComplex
            (RelativeProjectionFormula.identityCoefficients Y) (up ℕ) p).app G) ≪≫
        HomologicalComplex.extendSingleIso embeddingUpNat
          ((RelativeProjectionFormula.identityCoefficients Y).obj G) p (p : ℤ) rfl)) ≪≫
    ((DerivedCategory.singleFunctors
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y)))).shiftIso
        (-(p : ℤ)) (p : ℤ) 0 (by simp)).symm.app
          ((RelativeProjectionFormula.identityCoefficients Y).obj G)

/-- Transport the current projection-formula source to the negative shift of the
first-page tensor term, using coefficient placement, tensor shift, and direct-image shift. -/
def wedgeProjectionSourceIso {X Y S : Scheme.{u}} (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) :=
  let G := RingedSpace.DeRham.form b.toLRSHom.toShHom p
  let A := formDerived b p
  let E := (CanonicalTensor.pushforward (RelativeProjectionFormula.identitySquare f)).obj
    (DerivedPushforward.derivedComplex f)
  (CanonicalTensor.pushforward (RelativeProjectionFormula.scalarSquare b)).mapIso
      ((CanonicalTensor.tensor (𝟙 Y)).mapIso
        ((coefficientPlacementIso G p).prod (Iso.refl E)) ≪≫
        CanonicalTensor.shiftFirst (𝟙 Y) A E (-(p : ℤ))) ≪≫
    ((CanonicalTensor.pushforward (RelativeProjectionFormula.scalarSquare b)).commShiftIso
      (-(p : ℤ))).app ((CanonicalTensor.tensor (𝟙 Y)).obj (A, E))

end ProjectionSource

/-- The first page of the specified resolution, identified with the relative
projection-formula term through the actual graded comparison and negative shift. -/
noncomputable def wedgeRelativePageOneIso (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b)) (p : ℕ) (q : ℤ)
    [Smooth f] [QuasiCompact f] [QuasiSeparated f]
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u}
        (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hTensor : @Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y)))
      _ _ _ _ _ _ _] :
    ((sequence f b R).page 1 zero_le_one).X ((p : ℤ), q) ≅
      relativePageOneTerm f b p q :=
  wedgeInverseImagePageOneIso f b R p q ≪≫
    (DerivedCategory.homologyFunctor
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) ((p : ℤ) + q)).mapIso
      (RelativeProjectionFormula.formInverseImageIso f b p
        inferInstance inferInstance inferInstance).symm ≪≫
    (DerivedCategory.homologyFunctor
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) ((p : ℤ) + q)).mapIso
      (wedgeProjectionSourceIso f b p) ≪≫
    relativePageOneShiftIso f b p q

/-- Complete first-page computation: actual graded map, inverse of the specified
projection comparison on cohomology, and the cohomological shift comparison. -/
theorem wedgeRelativePageOneIso_hom (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b)) (p : ℕ) (q : ℤ)
    [Smooth f] [QuasiCompact f] [QuasiSeparated f]
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u}
        (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hTensor : @Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y)))
      _ _ _ _ _ _ _] :
    (wedgeRelativePageOneIso f b R p q).hom =
      (wedgeDerivedPageOneIso f b R (p : ℤ) q).hom ≫
        (Functor.RightDerived.Homotopy.cochainCohomologyFunctor
          (RelativeFilteredPushforward.pushforward f b) ((p : ℤ) + q)).map
          (wedgeInputGradedIso f b p).hom ≫
        (DerivedCategory.homologyFunctor
          (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) ((p : ℤ) + q)).map
          ((RelativeProjectionFormula.formInverseImageIso f b p
            inferInstance inferInstance inferInstance).inv ≫
            (wedgeProjectionSourceIso f b p).hom) ≫
        (relativePageOneShiftIso f b p q).hom := by
  let H := DerivedCategory.homologyFunctor
    (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) ((p : ℤ) + q)
  let a := (wedgeDerivedPageOneIso f b R (p : ℤ) q).hom
  let c := (Functor.RightDerived.Homotopy.cochainCohomologyFunctor
    (RelativeFilteredPushforward.pushforward f b) ((p : ℤ) + q)).map
      (wedgeInputGradedIso f b p).hom
  let x := (RelativeProjectionFormula.formInverseImageIso f b p
    inferInstance inferInstance inferInstance).inv
  let y := (wedgeProjectionSourceIso f b p).hom
  let z := (relativePageOneShiftIso f b p q).hom
  change (a ≫ c) ≫ H.map x ≫ H.map y ≫ z = a ≫ c ≫ H.map (x ≫ y) ≫ z
  calc
    _ = a ≫ c ≫ (H.map x ≫ H.map y) ≫ z :=
      (Category.assoc a c _).trans
        (congrArg (fun t => a ≫ c ≫ t) (Category.assoc (H.map x) (H.map y) z).symm)
    _ = _ := congrArg (fun t => a ≫ c ≫ t ≫ z) (H.map_comp x y).symm

/-- The normalized target comparison to right-derived cohomology of the geometric
input's underlying complex. -/
noncomputable abbrev wedgeDerivedTargetIso (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b)) (n : ℤ) :=
  (wedgeRealization f b R).targetIso n


/-- The geometric target comparison for the canonical composite triangle. It is the
realization target comparison, followed by the actual underlying-complex identification
and the canonical homotopy-localization comparison. -/
noncomputable def wedgeAbutmentIso (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b)) (n : ℤ)
    [hRelative : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u}
        (relativePushforwardHom
          (CommSq.mk (by simp) : CommSq f (f ≫ b) b (𝟙 S))))
      (ModuleQis.{u, u, u, u} (coefficientSite (f ≫ b)))] :
    (RelativeFilteredPushforward.filteredPushforward f b R).underlying.homology n ≅
      @relativeAbutment X Y S f (f ≫ b) b (CommSq.mk (by simp)) n hRelative :=
  wedgeDerivedTargetIso f b R n ≪≫
    (Functor.RightDerived.Homotopy.cochainCohomologyFunctor
      (RelativeFilteredPushforward.pushforward f b) n).mapIso
        (RelativeFilteredPushforward.inputUnderlyingIso f b) ≪≫
    (Functor.RightDerived.Homotopy.cohomologyFunctor
      (RelativeFilteredPushforward.pushforward f b) n).mapIso
        ((DerivedCategory.quotientCompQhIso _).symm.app
          ((RingedSpace.DeRham.complex
            (f.toLRSHom.toShHom ≫ b.toLRSHom.toShHom)).extend embeddingUpNat))

/-- The equation of a commutative triangle fixes its map to the base. -/
theorem triangle_eq_composite {f : X ⟶ Y} {a : X ⟶ S} {b : Y ⟶ S}
    (sq : CommSq f a b (𝟙 S)) : a = f ≫ b := by
  simpa only [Category.comp_id] using sq.w.symm

/-- The abutment for any specified commutative triangle. Only transport along
`sq.w` is used; the resolution, filtration and sequence are unchanged. -/
noncomputable def wedgeAbutmentIsoOfCommSq {f : X ⟶ Y} {a : X ⟶ S} {b : Y ⟶ S}
    (sq : CommSq f a b (𝟙 S))
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b)) (n : ℤ)
    [hRelative : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (relativePushforwardHom sq))
      (ModuleQis.{u, u, u, u} (coefficientSite a))] :
    (RelativeFilteredPushforward.filteredPushforward f b R).underlying.homology n ≅
      @relativeAbutment X Y S f a b sq n hRelative := by
  obtain rfl := triangle_eq_composite sq
  exact wedgeAbutmentIso f b R n

/-- On the canonical triangle, transport recovers the original comparison. -/
@[simp]
theorem wedgeAbutmentIsoOfCommSq_canonical (f : X ⟶ Y) (b : Y ⟶ S)
    (R : FilteredComplex.KInjectiveResolution
      (RelativeFilteredPushforward.inputFiltered f b)) (n : ℤ)
    [hRelative : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u}
        (relativePushforwardHom
          (CommSq.mk (by simp) : CommSq f (f ≫ b) b (𝟙 S))))
      (ModuleQis.{u, u, u, u} (coefficientSite (f ≫ b)))] :
    wedgeAbutmentIsoOfCommSq (CommSq.mk (by simp) : CommSq f (f ≫ b) b (𝟙 S)) R n =
      wedgeAbutmentIso f b R n := rfl

end RelativeSpectralSequence

/-- For a smooth morphism of schemes over a base, the filtered relative de Rham complex
produces a bounded cohomological spectral sequence with the displayed derived page and
abutment identifications, converging to the filtered-complex homology. -/
theorem existsRelativeSpectralSequence {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (a : X ⟶ S) (b : Y ⟶ S)
    (sq : CommSq f a b (𝟙 S)) [QuasiCompact f] [QuasiSeparated f] [Smooth f]
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u}
        (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hRelative : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (relativePushforwardHom sq))
      (ModuleQis.{u, u, u, u} (coefficientSite a))]
    [hTensor : @Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y)))
      _ _ _ _ _ _ _] :
    ∃ (K : FilteredComplex (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)))
      (E : CohomologicalSpectralSequence
        (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) 0)
      (associated : K.IsAssociated E)
      (pageOneIso : ∀ (p : ℕ) (q : ℤ),
        (E.page 1 zero_le_one).X ((p : ℤ), q) ≅
          @relativePageOneTerm X Y S f b p q hPush hRestr hTensor)
      (abutmentIso : ∀ n : ℤ,
        K.underlying.homology n ≅ @relativeAbutment X Y S f a b sq n hRelative),
      E.IsBounded ∧ Converges K E := sorry

end AlgebraicGeometry.Scheme.DeRham
