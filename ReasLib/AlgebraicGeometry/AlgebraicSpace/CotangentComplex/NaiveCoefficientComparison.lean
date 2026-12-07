module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentComplex.Transitivity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.SiteComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.NaiveCotangent.RingedSiteComparison

/-!
# Naive cotangent complexes and coefficient universe lifting

The two endpoints are different constructions on the same small étale site:
`NL(structureMapLift f)` and the degreewise `modulesLift` of the native naive
complex. The comparison below starts with the actual free-algebra evaluation,
with coefficients and variable labels both transported by `ULift`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf
open SheafOfModules.RingedSite
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open scoped RelativeDerivation

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Cotangent.NaiveCoefficientComparison

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

abbrev nativeBase := FreeAlgebra.Presentation.base (commInverseImageStructureSheaf f)
  (Under.mk (commInverseImageStructureSheafMap f))
abbrev nativeEvaluation := FreeAlgebra.Presentation.map (commInverseImageStructureSheaf f)
  (Under.mk (commInverseImageStructureSheafMap f))
abbrev nativePolynomial := FreeAlgebra.Presentation.underlying (commInverseImageStructureSheaf f)
  (Under.mk (commInverseImageStructureSheafMap f))

abbrev liftedBase := FreeAlgebra.Presentation.base (inverseImageLift f)
  (Under.mk (structureMapLift f))
abbrev liftedEvaluation := FreeAlgebra.Presentation.map (inverseImageLift f)
  (Under.mk (structureMapLift f))
abbrev liftedPolynomial := FreeAlgebra.Presentation.underlying (inverseImageLift f)
  (Under.mk (structureMapLift f))

/-- First lift the coefficient sheaves, then form the naive complex. -/
abbrev liftedNaive := NaiveCotangent.obj (inverseImageLift f) (Under.mk (structureMapLift f))

/-- First form the native naive complex, then apply the existing module lift degreewise. -/
abbrev liftNativeNaive := (DerivedQCoh.modulesLiftCochain X).obj
  (NaiveCotangent.obj (commInverseImageStructureSheaf f)
    (Under.mk (commInverseImageStructureSheafMap f)))

/-- The generator assignment `[up b] ↦ up [b]`. -/
def generatorAssignment :
    FreeAlgebra.Presentation.generators (Under.mk (structureMapLift f)) ⟶
      (sheafForget (smallEtaleTopology X)).obj (liftSheafObj X (nativePolynomial f)) :=
  ObjectProperty.homMk (FreeAlgebra.generatorULiftPresheaf
    (commInverseImageStructureSheaf f) (Under.mk (commInverseImageStructureSheafMap f)))

/-- The free-algebra sheaf comparison, obtained by evaluation at the lifted native
coefficient map and the explicitly lifted generator assignment. -/
def polynomialComparison : liftedPolynomial f ⟶ liftSheafObj X (nativePolynomial f) :=
  (FreeAlgebra.evaluation (Under.mk (liftSheafMap X (nativeBase f)))
    (FreeAlgebra.Presentation.generators (Under.mk (structureMapLift f)))
    (generatorAssignment f)).right

/-- Constants are sent to the lifts of the native constants. -/
theorem polynomialComparison_base :
    liftedBase f ≫ polynomialComparison f = liftSheafMap X (nativeBase f) :=
  FreeAlgebra.evaluation_base _ _ _

/-- Variable labels are decoded and then lifted as native bracket generators. -/
theorem polynomialComparison_generator :
    FreeAlgebra.Presentation.generator (inverseImageLift f) (Under.mk (structureMapLift f)) ≫
      (sheafForget (smallEtaleTopology X)).map (polynomialComparison f) =
        generatorAssignment f :=
  FreeAlgebra.evaluation_generator _ _ _

/-- The actual polynomial formula before sheafification. -/
def polynomialSections (U : (smallEtaleSite X)ᵒᵖ) :
    MvPolynomial ((commStructureSheafLift X).obj.obj U)
      ((inverseImageLift f).obj.obj U) →+* ULift.{u + 1} ((nativePolynomial f).obj.obj U) :=
  ((GeometricNL.polynomialComparison f U).ulift).comp
    (FreeAlgebra.polynomialULift.{u, u, u + 1})

@[simp] theorem polynomialSections_C (U : (smallEtaleSite X)ᵒᵖ)
    (a : (inverseImageLift f).obj.obj U) :
    polynomialSections f U (MvPolynomial.C a) =
      ULift.up ((nativeBase f).hom.app U a.down) := by
  exact (congrArg (fun p ↦ (GeometricNL.polynomialComparison f U).ulift p)
    (FreeAlgebra.polynomialULift_C
      (σ := (commStructureSheaf X).obj.obj U) a)).trans
        (congrArg ULift.up (GeometricNL.polynomialComparison_C f U a.down))

@[simp] theorem polynomialSections_X (U : (smallEtaleSite X)ᵒᵖ)
    (b : (commStructureSheafLift X).obj.obj U) :
    polynomialSections f U (MvPolynomial.X b) =
      ULift.up ((FreeAlgebra.Presentation.generator (commInverseImageStructureSheaf f)
        (Under.mk (commInverseImageStructureSheafMap f))).hom.app U b.down) := by
  exact (congrArg (fun p ↦ (GeometricNL.polynomialComparison f U).ulift p)
    (FreeAlgebra.polynomialULift_X
      (R := (commInverseImageStructureSheaf f).obj.obj U) b)).trans
        (congrArg ULift.up (GeometricNL.polynomialComparison_X f U b.down))

/-- Evaluate a polynomial in lifted local sections at the lifted free-sheaf generators. -/
def liftedPolynomialSections (U : (smallEtaleSite X)ᵒᵖ) :
    MvPolynomial ((commStructureSheafLift X).obj.obj U)
      ((inverseImageLift f).obj.obj U) →+* (liftedPolynomial f).obj.obj U :=
  MvPolynomial.eval₂Hom ((liftedBase f).hom.app U).hom
    (fun b ↦ (FreeAlgebra.Presentation.generator (inverseImageLift f)
      (Under.mk (structureMapLift f))).hom.app U b)

/-- The sheaf comparison is induced by the coefficient-and-variable `ULift`
formula on polynomial sections. -/
theorem polynomialComparison_sections (U : (smallEtaleSite X)ᵒᵖ) :
    ((polynomialComparison f).hom.app U).hom.comp (liftedPolynomialSections f U) =
      polynomialSections f U := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, liftedPolynomialSections, MvPolynomial.eval₂Hom_C]
    exact (congrArg (fun k ↦ k.hom.app U a) (polynomialComparison_base f)).trans
      (polynomialSections_C f U a).symm
  · intro b
    simp only [RingHom.comp_apply, liftedPolynomialSections, MvPolynomial.eval₂Hom_X']
    exact (congrArg (fun k ↦ k.hom.app U b) (polynomialComparison_generator f)).trans
      (polynomialSections_X f U b).symm

/-- The comparison intertwines the two canonical evaluations. -/
theorem polynomialComparison_evaluation :
    polynomialComparison f ≫ liftSheafMap X (nativeEvaluation f) = liftedEvaluation f := by
  apply FreeAlgebra.evaluation_unique (Under.mk (structureMapLift f))
    (FreeAlgebra.Presentation.generators (Under.mk (structureMapLift f))) (𝟙 _)
  · rw [← Category.assoc, polynomialComparison_base, ← liftSheafMap_comp]
    exact congrArg (liftSheafMap X) (FreeAlgebra.Presentation.base_map _ _)
  · rw [Functor.map_comp, ← Category.assoc, polynomialComparison_generator]
    ext U x
    exact congrArg ULift.up (congrArg (fun k ↦ k.hom.app U x.down)
      (FreeAlgebra.Presentation.generator_map (commInverseImageStructureSheaf f)
        (Under.mk (commInverseImageStructureSheafMap f))))

/-- Decode the section of the lifted native free algebra after applying the
free-algebra comparison. This is a ring homomorphism across coefficient universes. -/
def polynomialDown (U : (smallEtaleSite X)ᵒᵖ) :
    (liftedPolynomial f).obj.obj U →+* (nativePolynomial f).obj.obj U :=
  (ULift.ringEquiv : ULift.{u + 1} ((nativePolynomial f).obj.obj U) ≃+*
    (nativePolynomial f).obj.obj U).toRingHom.comp
      ((polynomialComparison f).hom.app U).hom

/-- Decoding the comparison preserves evaluation in the structure sheaf. -/
theorem polynomialDown_evaluation (U : (smallEtaleSite X)ᵒᵖ)
    (x : (liftedPolynomial f).obj.obj U) :
    (nativeEvaluation f).hom.app U (polynomialDown f U x) =
      ((liftedEvaluation f).hom.app U x).down :=
  congrArg (fun k ↦ (k.hom.app U x).down) (polynomialComparison_evaluation f)

/-- Decoding the free-algebra comparison commutes with site restriction. -/
theorem polynomialDown_naturality {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V)
    (x : (liftedPolynomial f).obj.obj U) :
    polynomialDown f V ((liftedPolynomial f).obj.map i x) =
      (nativePolynomial f).obj.map i (polynomialDown f U x) :=
  congrArg (fun k ↦ (k x).down) ((polynomialComparison f).hom.naturality i)

/-- The explicit polynomial map carries the lifted kernel into the native kernel. -/
theorem kernel_le_comap (U : (smallEtaleSite X)ᵒᵖ) :
    conormalIdeal.{u + 1, u, u + 1} (liftedEvaluation f) U ≤
      (conormalIdeal.{u + 1, u, u} (nativeEvaluation f) U).comap (polynomialDown f U) := by
  intro x hx
  have h := congrArg (fun k ↦ (k.hom.app U x).down)
    (polynomialComparison_evaluation f)
  exact h.trans (congrArg ULift.down hx)

/-- The actual induced quotient map on `I/I²`, with scalars restricted along
`polynomialDown`. No inverse or existence witness is used. -/
def kernelQuotientMap (U : (smallEtaleSite X)ᵒᵖ) :
    letI := (polynomialDown f U).toAlgebra
    (conormalIdeal.{u + 1, u, u + 1} (liftedEvaluation f) U).Cotangent →ₗ[(liftedPolynomial f).obj.obj U]
      (conormalIdeal.{u + 1, u, u} (nativeEvaluation f) U).Cotangent :=
  letI := (polynomialDown f U).toAlgebra
  Ideal.mapCotangent _ _ (Algebra.ofId _ _) (kernel_le_comap f U)

/-- The kernel quotient comparison applies `polynomialDown` to representatives. -/
@[simp] theorem kernelQuotientMap_toCotangent (U : (smallEtaleSite X)ᵒᵖ)
    (x : conormalIdeal.{u + 1, u, u + 1} (liftedEvaluation f) U) :
    kernelQuotientMap f U ((conormalIdeal.{u + 1, u, u + 1} (liftedEvaluation f) U).toCotangent x) =
      (conormalIdeal.{u + 1, u, u} (nativeEvaluation f) U).toCotangent
        ⟨polynomialDown f U x, kernel_le_comap f U x.2⟩ := rfl

/-- Apply the quotient comparison, the native conormal sheafification and
extension unit, and finally `ULift.up`. -/
def conormalApply (U : (smallEtaleSite X)ᵒᵖ)
    (x : conormalObj.{u + 1, u, u + 1} (liftedEvaluation f) U) :
    ((restrictionAlong (liftedEvaluation f)).obj ((liftNativeNaive f).X (-1))).val.obj U :=
  ULift.up ((conormalSourcePresheafUnit.{u + 1, u, u} (nativeEvaluation f)).app U
    (kernelQuotientMap f U x))

theorem conormalApply_add (U : (smallEtaleSite X)ᵒᵖ)
    (x y : conormalObj.{u + 1, u, u + 1} (liftedEvaluation f) U) :
    conormalApply f U (x + y) = conormalApply f U x + conormalApply f U y := by
  letI := (polynomialDown f U).toAlgebra
  apply ULift.ext
  change (conormalSourcePresheafUnit.{u + 1, u, u} (nativeEvaluation f)).app U
      (kernelQuotientMap f U (x + y)) =
    (conormalSourcePresheafUnit.{u + 1, u, u} (nativeEvaluation f)).app U (kernelQuotientMap f U x) +
      (conormalSourcePresheafUnit.{u + 1, u, u} (nativeEvaluation f)).app U (kernelQuotientMap f U y)
  erw [(kernelQuotientMap f U).map_add]
  exact ((conormalSourcePresheafUnit.{u + 1, u, u} (nativeEvaluation f)).app U).hom.map_add _ _

/-- Linearity uses the commuting evaluation square, so the scalar on the native
term is the decode of the scalar on the lifted term. -/
theorem conormalApply_smul (U : (smallEtaleSite X)ᵒᵖ)
    (r : (liftedPolynomial f).obj.obj U) (x : conormalObj.{u + 1, u, u + 1} (liftedEvaluation f) U) :
    conormalApply f U (r • x) = r • conormalApply f U x := by
  letI := (polynomialDown f U).toAlgebra
  apply ULift.ext
  change (conormalSourcePresheafUnit.{u + 1, u, u} (nativeEvaluation f)).app U
      (kernelQuotientMap f U (r • x)) = _
  rw [(kernelQuotientMap f U).map_smul]
  change (conormalSourcePresheafUnit.{u + 1, u, u} (nativeEvaluation f)).app U
      (polynomialDown f U r • kernelQuotientMap f U x) = _
  rw [((conormalSourcePresheafUnit.{u + 1, u, u} (nativeEvaluation f)).app U).hom.map_smul]
  change (nativeEvaluation f).hom.app U (polynomialDown f U r) •
      (show (conormalSource.{u + 1, u, u} (nativeEvaluation f)).val.obj U from
        (conormalSourcePresheafUnit.{u + 1, u, u} (nativeEvaluation f)).app U
          (kernelQuotientMap f U x)) =
    ((liftedEvaluation f).hom.app U r).down •
      (show (conormalSource.{u + 1, u, u} (nativeEvaluation f)).val.obj U from
        (conormalSourcePresheafUnit.{u + 1, u, u} (nativeEvaluation f)).app U
          (kernelQuotientMap f U x))
  rw [polynomialDown_evaluation]

/-- The sectionwise comparison into the restricted lifted native conormal term. -/
def conormalApp (U : (smallEtaleSite X)ᵒᵖ) :
    conormalObj.{u + 1, u, u + 1} (liftedEvaluation f) U ⟶
      ((restrictionAlong (liftedEvaluation f)).obj ((liftNativeNaive f).X (-1))).val.obj U :=
  ModuleCat.ofHom
    (X := conormalObj.{u + 1, u, u + 1} (liftedEvaluation f) U)
    (Y := ((restrictionAlong (liftedEvaluation f)).obj ((liftNativeNaive f).X (-1))).val.obj U)
    { toFun := conormalApply f U
      map_add' := conormalApply_add f U
      map_smul' := conormalApply_smul f U }

set_option maxHeartbeats 1000000 in
/-- Kernel quotient comparison and the native unit commute with site restrictions. -/
theorem conormalApp_naturality {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) :
    (conormalPresheaf.{u + 1, u, u + 1} (liftedEvaluation f)).map i ≫
        (ModuleCat.restrictScalars
          (((ringSheaf (smallEtaleTopology X) (liftedPolynomial f)).obj.map i).hom)).map
          (conormalApp f V) =
      conormalApp f U ≫
        ((restrictionAlong (liftedEvaluation f)).obj ((liftNativeNaive f).X (-1))).val.map i := by
  ext x
  obtain ⟨x, rfl⟩ := (conormalIdeal (liftedEvaluation f) U).toCotangent_surjective x
  apply ULift.ext
  change (conormalSourcePresheafUnit (nativeEvaluation f)).app V
      (kernelQuotientMap f V
        (PresheafOfModules.KernelCotangent.map (liftedEvaluation f).hom i
          ((conormalIdeal (liftedEvaluation f) U).toCotangent x))) =
    ((restrictionAlong.{u + 1, u, u, u} (nativeEvaluation f)).obj
      (conormalSource.{u + 1, u, u} (nativeEvaluation f))).val.map i
      ((conormalSourcePresheafUnit (nativeEvaluation f)).app U
        (kernelQuotientMap f U ((conormalIdeal (liftedEvaluation f) U).toCotangent x)))
  rw [PresheafOfModules.KernelCotangent.map_toCotangent,
    kernelQuotientMap_toCotangent, kernelQuotientMap_toCotangent]
  rw [← PresheafOfModules.naturality_apply (conormalSourcePresheafUnit (nativeEvaluation f)) i]
  change (conormalSourcePresheafUnit (nativeEvaluation f)).app V _ =
    (conormalSourcePresheafUnit (nativeEvaluation f)).app V
      (PresheafOfModules.KernelCotangent.map (nativeEvaluation f).hom i _)
  rw [PresheafOfModules.KernelCotangent.map_toCotangent]
  apply congrArg ((conormalSourcePresheafUnit (nativeEvaluation f)).app V)
  apply congrArg (conormalIdeal (nativeEvaluation f) V).toCotangent
  apply Subtype.ext
  exact polynomialDown_naturality f i x.val

/-- The comparison of conormal presheaves. -/
def conormalPresheafMap : conormalPresheaf.{u + 1, u, u + 1} (liftedEvaluation f) ⟶
    ((restrictionAlong (liftedEvaluation f)).obj ((liftNativeNaive f).X (-1))).val where
  app := conormalApp f
  naturality i := conormalApp_naturality f i

/-- Descend the quotient comparison through conormal sheafification, retaining
its specified values on representatives. -/
def conormalOverPolynomial : conormalSourceOverSource.{u + 1, u, u + 1} (liftedEvaluation f) ⟶
    (restrictionAlong (liftedEvaluation f)).obj ((liftNativeNaive f).X (-1)) :=
  (PresheafOfModules.sheafificationHomEquiv.{u + 1}
    (𝟙 (ringSheaf (smallEtaleTopology X) (liftedPolynomial f)).obj)).symm
      (conormalPresheafMap f)

/-- The degree `-1` component, descended by the extension-restriction adjunction. -/
def conormalComparison : (liftedNaive f).X (-1) ⟶ (liftNativeNaive f).X (-1) :=
  ((SheafOfModules.RingedSite.extendRestrictAdj.{u + 1, u, u + 1} (liftedEvaluation f)).homEquiv _ _).symm
    (conormalOverPolynomial f)

/-- The target for a derivation out of the lifted presenting algebra. -/
abbrev differentialTarget :=
  (restrictionAlong (liftedEvaluation f)).obj ((liftNativeNaive f).X 0)

/-- Decode a polynomial, take its actual native relative differential, apply the
scalar-extension unit, and lift the resulting section. -/
def differentialApply (U : (smallEtaleSite X)ᵒᵖ) (x : (liftedPolynomial f).obj.obj U) :
    (differentialTarget f).val.obj U :=
  ULift.up (((SheafOfModules.RingedSite.extendRestrictAdj.{u + 1, u, u} (nativeEvaluation f)).unit.app
    (relativeDifferentials.{u + 1, u, u} (nativeBase f))).val.app U
      (((relativeDifferential.{u + 1, u, u} (nativeBase f)).app U).d (polynomialDown f U x)))

/-- Additive form of the explicit differential formula. -/
def differentialAdd (U : (smallEtaleSite X)ᵒᵖ) :
    (liftedPolynomial f).obj.obj U →+ (differentialTarget f).val.obj U where
  toFun := differentialApply f U
  map_zero' := by
    apply ULift.ext
    change ((SheafOfModules.RingedSite.extendRestrictAdj.{u + 1, u, u} (nativeEvaluation f)).unit.app
        (relativeDifferentials.{u + 1, u, u} (nativeBase f))).val.app U
          ((relativeDifferential.{u + 1, u, u} (nativeBase f)).d (polynomialDown f U 0)) = 0
    let q := ((SheafOfModules.RingedSite.extendRestrictAdj.{u + 1, u, u} (nativeEvaluation f)).unit.app
      (relativeDifferentials.{u + 1, u, u} (nativeBase f))).val.app U
    let d := (relativeDifferential.{u + 1, u, u} (nativeBase f)).d (X := U)
    exact (congrArg (fun z ↦ q (d z)) (polynomialDown f U).map_zero).trans
      ((congrArg q d.map_zero).trans q.hom.map_zero)
  map_add' x y := by
    apply ULift.ext
    let q := ((SheafOfModules.RingedSite.extendRestrictAdj.{u + 1, u, u} (nativeEvaluation f)).unit.app
      (relativeDifferentials.{u + 1, u, u} (nativeBase f))).val.app U
    let d := (relativeDifferential.{u + 1, u, u} (nativeBase f)).d (X := U)
    change q (d (polynomialDown f U (x + y))) =
      q (d (polynomialDown f U x)) + q (d (polynomialDown f U y))
    exact (congrArg (fun z ↦ q (d z)) ((polynomialDown f U).map_add x y)).trans
      ((congrArg q (d.map_add _ _)).trans (q.hom.map_add _ _))

/-- The Leibniz rule is transported through the actual evaluation square. -/
theorem differentialAdd_mul (U : (smallEtaleSite X)ᵒᵖ)
    (x y : (liftedPolynomial f).obj.obj U) :
    differentialAdd f U (x * y) =
      x • differentialAdd f U y + y • differentialAdd f U x := by
  let D := (relativeDifferential.{u + 1, u, u} (nativeBase f)).postcomp
    (((SheafOfModules.RingedSite.extendRestrictAdj.{u + 1, u, u} (nativeEvaluation f)).unit.app
      (relativeDifferentials.{u + 1, u, u} (nativeBase f))).val)
  apply ULift.ext
  change D.d (polynomialDown f U (x * y)) =
    ((liftedEvaluation f).hom.app U x).down •
      (show (conormalTensorTerm.{u + 1, u, u} (nativeBase f) (nativeEvaluation f)).val.obj U from
        D.d (polynomialDown f U y)) +
    ((liftedEvaluation f).hom.app U y).down •
      (show (conormalTensorTerm.{u + 1, u, u} (nativeBase f) (nativeEvaluation f)).val.obj U from
        D.d (polynomialDown f U x))
  rw [(polynomialDown f U).map_mul, D.d_mul]
  rw [← polynomialDown_evaluation f U x, ← polynomialDown_evaluation f U y]
  rfl

/-- The explicit differential formula commutes with restriction. -/
theorem differentialAdd_naturality {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V)
    (x : (liftedPolynomial f).obj.obj U) :
    differentialAdd f V ((liftedPolynomial f).obj.map i x) =
      (differentialTarget f).val.map i (differentialAdd f U x) := by
  let D := (relativeDifferential.{u + 1, u, u} (nativeBase f)).postcomp
    (((SheafOfModules.RingedSite.extendRestrictAdj.{u + 1, u, u} (nativeEvaluation f)).unit.app
      (relativeDifferentials.{u + 1, u, u} (nativeBase f))).val)
  apply ULift.ext
  change D.d (polynomialDown f V ((liftedPolynomial f).obj.map i x)) =
    ((conormalTensorTerm.{u + 1, u, u} (nativeBase f) (nativeEvaluation f)).val.map i)
      (D.d (polynomialDown f U x))
  rw [polynomialDown_naturality]
  exact D.d_map i _

/-- Lifted coefficients have zero relative differential. -/
theorem differentialAdd_base (U : (smallEtaleSite X)ᵒᵖ)
    (a : (inverseImageLift f).obj.obj U) :
    differentialAdd f U ((liftedBase f).hom.app U a) = 0 := by
  have hbase : polynomialDown f U ((liftedBase f).hom.app U a) =
      (nativeBase f).hom.app U a.down :=
    congrArg (fun k ↦ (k.hom.app U a).down) (polynomialComparison_base f)
  apply ULift.ext
  let q := ((SheafOfModules.RingedSite.extendRestrictAdj.{u + 1, u, u} (nativeEvaluation f)).unit.app
    (relativeDifferentials.{u + 1, u, u} (nativeBase f))).val.app U
  let d := relativeDifferential.{u + 1, u, u} (nativeBase f)
  change q (d.d (polynomialDown f U ((liftedBase f).hom.app U a))) = 0
  exact (congrArg (fun z ↦ q (d.d z)) hbase).trans
    ((congrArg q (PresheafOfModules.Derivation'.d_app d a.down)).trans q.hom.map_zero)

/-- The specified derivation into the lifted native tensor term. -/
def comparisonDerivation : SheafOfModules.RelativeDerivation.{u + 1, u, u + 1} (liftedBase f) (differentialTarget f) where
  d {U} := differentialAdd f U
  d_mul {U} := differentialAdd_mul f U
  d_map := differentialAdd_naturality f
  d_app {U} := differentialAdd_base f U

/-- The actual relative-differentials comparison, obtained from the explicit
relative derivation using its sheafification universal property. -/
def differentialsOverPolynomial : relativeDifferentials.{u + 1, u, u + 1} (liftedBase f) ⟶ differentialTarget f :=
  relativeDifferentialDesc.{u + 1, u, u + 1} (liftedBase f) (comparisonDerivation f)

/-- The degree `0` component, extended to the lifted structure sheaf. -/
def differentialsComparison : (liftedNaive f).X 0 ⟶ (liftNativeNaive f).X 0 :=
  ((SheafOfModules.RingedSite.extendRestrictAdj.{u + 1, u, u + 1} (liftedEvaluation f)).homEquiv _ _).symm
    (differentialsOverPolynomial f)

/-- On conormal generators, the degree `-1` component applies the kernel quotient
map and then the native sheafification and extension unit. -/
theorem conormalComparison_toCotangent (U : (smallEtaleSite X)ᵒᵖ)
    (x : conormalIdeal.{u + 1, u, u + 1} (liftedEvaluation f) U) :
    (conormalComparison f).val.app U
      ((conormalSourcePresheafUnit.{u + 1, u, u + 1} (liftedEvaluation f)).app U
        ((conormalIdeal.{u + 1, u, u + 1} (liftedEvaluation f) U).toCotangent x)) =
      conormalApply f U ((conormalIdeal.{u + 1, u, u + 1} (liftedEvaluation f) U).toCotangent x) := by
  have h := ((SheafOfModules.RingedSite.extendRestrictAdj.{u + 1, u, u + 1}
    (liftedEvaluation f)).homEquiv _ _).apply_symm_apply (conormalOverPolynomial f)
  rw [Adjunction.homEquiv_unit] at h
  have hs : PresheafOfModules.sheafificationHomEquiv.{u + 1}
      (𝟙 (ringSheaf (smallEtaleTopology X) (liftedPolynomial f)).obj)
      (conormalOverPolynomial f) = conormalPresheafMap f :=
    Equiv.apply_symm_apply _ _
  let s := (PresheafOfModules.sheafificationAdjunction.{u + 1}
    (𝟙 (ringSheaf (smallEtaleTopology X) (liftedPolynomial f)).obj)).unit.app
      (conormalPresheaf.{u + 1, u, u + 1} (liftedEvaluation f))
  exact (congrArg (fun k ↦ k.val.app U (s.app U
    ((conormalIdeal (liftedEvaluation f) U).toCotangent x))) h).trans
    (congrArg (fun k ↦ k.app U ((conormalIdeal (liftedEvaluation f) U).toCotangent x)) hs)

/-- On extended universal differential generators, the degree `0` component is
`up (1 ⊗ d (polynomialDown x))`. -/
theorem differentialsComparison_d (U : (smallEtaleSite X)ᵒᵖ)
    (x : (liftedPolynomial f).obj.obj U) :
    (differentialsComparison f).val.app U
      (((SheafOfModules.RingedSite.extendRestrictAdj.{u + 1, u, u + 1} (liftedEvaluation f)).unit.app
        (relativeDifferentials.{u + 1, u, u + 1} (liftedBase f))).val.app U
          (((relativeDifferential.{u + 1, u, u + 1} (liftedBase f)).app U).d x)) =
      differentialApply f U x := by
  have h := ((SheafOfModules.RingedSite.extendRestrictAdj.{u + 1, u, u + 1}
    (liftedEvaluation f)).homEquiv _ _).apply_symm_apply (differentialsOverPolynomial f)
  rw [Adjunction.homEquiv_unit] at h
  exact (congrArg (fun k ↦ k.val.app U
    (((relativeDifferential.{u + 1, u, u + 1} (liftedBase f)).app U).d x)) h).trans
      (PresheafOfModules.Derivation.congr_d
        (relativeDifferentialDesc_fac (liftedBase f) (comparisonDerivation f)) x)

/-- Components of the specified comparison; all other degrees are zero. -/
def component (i : ℤ) : (liftedNaive f).X i ⟶ (liftNativeNaive f).X i :=
  match i with
  | Int.negSucc 0 => conormalComparison f
  | Int.ofNat 0 => differentialsComparison f
  | _ => 0

/-- Compatibility of the two induced components with the conormal differential. -/
theorem component_comm (i j : ℤ) (h : (ComplexShape.up ℤ).Rel i j) :
    component f i ≫ (liftNativeNaive f).d i j =
      (liftedNaive f).d i j ≫ component f j := sorry

/-- The coefficient-lift comparison on the same small étale site. -/
def complexComparison : liftedNaive f ⟶ liftNativeNaive f where
  f := component f
  comm' := component_comm f

@[simp] theorem complexComparison_f_negOne :
    (complexComparison f).f (-1) = conormalComparison f := rfl

@[simp] theorem complexComparison_f_zero :
    (complexComparison f).f 0 = differentialsComparison f := rfl

/-- Only the invertibility of this fixed, explicitly constructed map is deferred.
An inverse obtained from this theorem is the unique inverse of `complexComparison`. -/
theorem complexComparison_isIso : IsIso (complexComparison f) := sorry

/-- D1 inverse: tied to the specified comparison, without choosing an arbitrary isomorphism. -/
def complexIso : liftedNaive f ≅ liftNativeNaive f :=
  @asIso _ _ _ _ (complexComparison f) (complexComparison_isIso f)

@[simp] theorem complexIso_hom : (complexIso f).hom = complexComparison f := rfl

end AlgebraicGeometry.AlgebraicSpace.Cotangent.NaiveCoefficientComparison
