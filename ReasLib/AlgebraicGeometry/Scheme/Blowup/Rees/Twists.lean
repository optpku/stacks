module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Rees
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Sections
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Rees
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal

/-!
# Canonical integral twists on the native Rees blowup

The native Rees construction already fixes the scheme and its affine charts.  This file exposes
that construction as a reusable source of integral twist modules, their local Serre comparisons,
and the descended unit and multiplication. The remaining algebra laws are named propositions; no
arbitrary twisting family or alternate blowup is introduced here.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Blowup.ReesTwists

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The native Rees chart at an affine open. -/
@[implicit_reducible] def chart (U : X.affineOpens) :
    (Blowup.reesπ I ⁻¹ᵁ (U : X.Opens)).toScheme ≅
      Proj (ReesAlgebra.Grading.grade (I.ideal U)) :=
  Blowup.reesAffineOpenIso I U

/-- The canonical local integral twist on a Rees chart. -/
@[implicit_reducible] def chartTwist (U : X.affineOpens) (n : ℤ) :
    (Proj (ReesAlgebra.Grading.grade (I.ideal U))).Modules :=
  Proj.AssociatedModule.twistingSheaf (ReesAlgebra.Grading.grade (I.ideal U)) n

/-- The canonical transition of local twists is the homogeneous-fraction map induced by
coefficient restriction. -/
def chartTransition {U V : X.affineOpens} (h : U ≤ V) (n : ℤ) :
    (Scheme.Modules.pullback (Blowup.ReesGluing.transition I h)).obj (chartTwist I V n) ≅
      chartTwist I U n :=
  Blowup.ReesGluing.twistTransition I h n

/-- The globally descended twist module in every integer degree. -/
@[implicit_reducible] def twist (n : ℤ) : (Blowup.reesScheme I).Modules :=
  Blowup.reesTwist I n

/-- Every canonical Rees twist is quasi-coherent. -/
theorem twist_isQuasicoherent (n : ℤ) : (twist I n).IsQuasicoherent :=
  Blowup.reesTwist_isQuasicoherent I n

/-- The fixed comparison from the affine Serre twisting sheaf to the descended twist. -/
def affineIso (U : X.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback (chart I U).hom).obj (chartTwist I U n) ≅
      Scheme.Modules.restrict (twist I n)
        (Blowup.reesπ I ⁻¹ᵁ (U : X.Opens)).ι :=
  Blowup.reesTwistAffineIso I n U

/-- The fixed Serre presentation of the affine polynomial Rees grading. -/
def sourcePresentation (U : X.affineOpens) :
    ProjTwistPresentation (ReesAlgebra.Grading.grade (I.ideal U)) :=
  ProjTwistPresentation.serre (ReesAlgebra.Grading.grade (I.ideal U))

/-- The canonical comparison changes only the auxiliary regular-module scalar ring.
Both directions preserve the underlying homogeneous fraction in every integer degree. -/
def sourcePresentationTwistIso (U : X.affineOpens) (n : ℤ) :
    (sourcePresentation I U).actualTwist n ≅ chartTwist I U n :=
  (Proj.AssociatedModule.RegularScalarComparison.iso
    (ReesAlgebra.Grading.grade (I.ideal U)) n).symm

/-- The prescribed descent comparison in the standard presentation coordinates. -/
def chartIso (U : X.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback (chart I U).hom).obj
        ((sourcePresentation I U).actualTwist n) ≅
      Scheme.Modules.restrict (twist I n)
        (Blowup.reesπ I ⁻¹ᵁ (U : X.Opens)).ι :=
  (Scheme.Modules.pullback (chart I U).hom).mapIso
      (sourcePresentationTwistIso I U n) ≪≫ affineIso I U n

/-- The local degree-`n` section attached to an element of the `n`-th ideal power. -/
noncomputable def chartSection (U : X.affineOpens) (n : ℕ) (a : ReesAlgebra.Grading.grade (I.ideal U) n) :
    Γ(chartTwist I U (n : ℤ), ⊤) :=
  Proj.AssociatedModule.degreeZeroToGlobalSections
    (ReesAlgebra.Grading.grade (I.ideal U))
    (GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading
        (ReesAlgebra.Grading.grade (I.ideal U))) (n : ℤ))
    ⟨a.1, by simpa using a.2⟩

/-- Changing the auxiliary scalar ring carries the presentation's section `a/1`
to the existing chart section with exactly the same numerator and denominator. -/
@[simp] theorem sourcePresentationTwistIso_section (U : X.affineOpens) (n : ℕ)
    (a : ReesAlgebra.Grading.grade (I.ideal U) n) :
    (Scheme.Modules.globalSectionsMap (sourcePresentationTwistIso I U (n : ℤ)).hom).hom
        (((sourcePresentation I U).actualSectionMap n).hom a) = chartSection I U n a := by
  apply Subtype.ext
  funext x
  apply Subtype.ext
  rfl

set_option maxHeartbeats 1600000 in
/-- A chart section is linear over the base ring through the canonical degree-zero map. -/
theorem chartSection_smul (U : X.affineOpens) (n : ℕ) (r : Γ(X, U))
    (a : ReesAlgebra.Grading.grade (I.ideal U) n) :
    chartSection I U n (r • a) =
      Proj.AssociatedModule.degreeZeroRingHom (ReesAlgebra.Grading.grade (I.ideal U))
        (ReesAlgebra.Grading.zeroAlgebraMap (I.ideal U) r) • chartSection I U n a := by
  dsimp only [chartSection]
  have h := (Proj.AssociatedModule.degreeZeroToGlobalSections
    (ReesAlgebra.Grading.grade (I.ideal U))
    (GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading
        (ReesAlgebra.Grading.grade (I.ideal U))) (n : ℤ))).map_smul
      (ReesAlgebra.Grading.zeroAlgebraMap (I.ideal U) r)
      ⟨a.1, by simpa using a.2⟩
  refine Eq.trans ?_ h
  apply congrArg (Proj.AssociatedModule.degreeZeroToGlobalSections
    (ReesAlgebra.Grading.grade (I.ideal U))
    (GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading
        (ReesAlgebra.Grading.grade (I.ideal U))) (n : ℤ)))
  apply Subtype.ext
  exact Algebra.smul_def r a.1

/-- The canonical degree-zero chart section. -/
noncomputable def chartOne (U : X.affineOpens) :
    Γ(chartTwist I U 0, ⊤) :=
  chartSection I U 0 (1 : ReesAlgebra.Grading.grade (I.ideal U) 0)

/-- The canonical homogeneous multiplication of chart sections. -/
noncomputable def chartMul (U : X.affineOpens) (n m : ℕ)
    (a : ReesAlgebra.Grading.grade (I.ideal U) n)
    (b : ReesAlgebra.Grading.grade (I.ideal U) m) :
    Γ(chartTwist I U (n + m : ℤ), ⊤) :=
  chartSection I U (n + m) ((SetLike.gMul (ReesAlgebra.Grading.grade (I.ideal U))).mul a b)

/-- Comparison of a canonical chart section with the global descended twist over the affine base.
The formula uses only `reesAffineOpenIso` and `reesTwistAffineIso`. -/
noncomputable def affineSectionComparison (U : X.affineOpens) (n : ℕ)
    (a : ReesAlgebra.Grading.grade (I.ideal U) n) :
    Γ((Scheme.Modules.pushforward (Blowup.reesπ I)).obj (twist I (n : ℤ)),
      (U : X.Opens)) :=
  Eq.mp
    (congrArg (fun V : (Blowup.reesScheme I).Opens ↦
      (Γ(twist I (n : ℤ), V) : Type u)) (by simp))
    ((Scheme.Modules.restrictAppIso
        (Blowup.reesπ I ⁻¹ᵁ (U : X.Opens)).ι (twist I (n : ℤ)) ⊤).hom
      ((Scheme.Modules.globalSectionsMap (affineIso I U (n : ℤ)).hom).hom
        ((Scheme.Modules.globalSectionsPullback (chart I U).hom
          (chartTwist I U (n : ℤ))).hom
          (chartSection I U n a))))

/-- Convert a section of the canonical Rees degree-`n` module on an affine open to the
corresponding homogeneous element of the local Rees algebra. -/
noncomputable def sourceSectionToGrade (U : X.affineOpens) (n : ℕ)
    (s : (Scheme.IdealSheafData.reesAlgebraObj I (n : ℤ)).val.obj
      (Opposite.op (U : X.Opens))) : ReesAlgebra.Grading.grade (I.ideal U) n :=
  Scheme.IdealSheafData.reesSectionsGradeEquiv I n U s

/-- The source comparison is the canonical affine Rees-degree equivalence. -/
@[simp] theorem sourceSectionToGrade_eq (U : X.affineOpens) (n : ℕ)
    (s : (Scheme.IdealSheafData.reesAlgebraObj I (n : ℤ)).val.obj
      (Opposite.op (U : X.Opens))) :
    sourceSectionToGrade I U n s =
      Scheme.IdealSheafData.reesSectionsGradeEquiv I n U s := rfl

/-! The operations below are descended morphisms on the *existing* equalizers.
The local maps are adjoints of the actual fraction unit and multiplication. -/

open Scheme.RelativeProjTwist.ModuleDescent Scheme.Modules
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite

/-- The actual inclusion of the affine Proj chart in the fixed Rees scheme. -/
abbrev chartInclusion (U : X.affineOpens) :=
  inclusion (Blowup.ReesGluing.twistGluingData I 0) (Blowup.reesRealization I) U

/-- The local unit, pushed forward from the actual affine Serre algebra. -/
def localUnit (U : X.affineOpens) :
    SheafOfModules.unit (Blowup.reesScheme I).ringCatSheaf ⟶
      localDirectImage (Blowup.ReesGluing.twistGluingData I 0)
        (Blowup.reesRealization I) U :=
  SheafOfModules.unitToPushforwardObjUnit (chartInclusion I U).toRingCatSheafHom ≫
    (pushforward (chartInclusion I U)).map
      (Proj.AssociatedModule.CanonicalAlgebra.unitHom
        (ReesAlgebra.Grading.grade (I.ideal U)))

/-- Coefficient restriction preserves the fraction one. -/
theorem localUnit_restriction (I : X.IdealSheafData)
    {U V : X.affineOpens} (h : U ≤ V) :
    localUnit I U = localUnit I V ≫
      restriction (Blowup.ReesGluing.twistGluingData I 0) (Blowup.reesRealization I) h := by
  sorry

/-- The global degree-zero unit is the lift of the specified chart units. -/
def unitHom : SheafOfModules.unit (Blowup.reesScheme I).ringCatSheaf ⟶ twist I 0 :=
  lift (Blowup.ReesGluing.twistGluingData I 0) (Blowup.reesRealization I)
    (localUnit I) (localUnit_restriction I)

/-- Evaluation of the global unit recovers the actual local fraction unit. -/
@[reassoc (attr := simp)]
theorem unitHom_evaluation (U : X.affineOpens) :
    unitHom I ≫ evaluation (Blowup.ReesGluing.twistGluingData I 0)
      (Blowup.reesRealization I) U = localUnit I U :=
  lift_evaluation (Blowup.ReesGluing.twistGluingData I 0) (Blowup.reesRealization I)
    (localUnit I) (localUnit_restriction I) U

/-- The specified global unit is invertible, as can be checked on the affine cover.
This obligation concerns the displayed map, not an unspecified isomorphism. -/
theorem unitHom_isIso (I : X.IdealSheafData) : IsIso (unitHom I) := by
  sorry

/-- The zero-twist comparison is the unique inverse of the descended fraction unit (D1). -/
def twist_zero : twist I 0 ≅ SheafOfModules.unit (Blowup.reesScheme I).ringCatSheaf := by
  letI := unitHom_isIso I
  exact (asIso (unitHom I)).symm

/-- Evaluate the fixed matching-family twist on its local affine Proj. -/
abbrev chartEvaluation (n : ℤ) (U : X.affineOpens) :=
  localComparison (Blowup.ReesGluing.twistGluingData I n) (Blowup.reesRealization I) U

/-- Local multiplication of arbitrary integer twists, adjoint to actual fraction multiplication.
Both input sections come from the fixed global equalizers. -/
def localMul (a b : ℤ) (U : X.affineOpens) :
    twist I a ⊗ twist I b ⟶
      localDirectImage (Blowup.ReesGluing.twistGluingData I (a + b))
        (Blowup.reesRealization I) U :=
  (pullbackPushforwardAdjunction (chartInclusion I U)).homEquiv _ _
    ((pullbackTensorIso (chartInclusion I U) (twist I a) (twist I b)).hom ≫
      (chartEvaluation I a U ⊗ₘ chartEvaluation I b U) ≫
        Proj.AssociatedModule.CanonicalAlgebra.mulHom
          (ReesAlgebra.Grading.grade (I.ideal U)) a b)

/-- Coefficient restriction commutes with multiplication of homogeneous fractions. -/
theorem localMul_restriction (I : X.IdealSheafData) (a b : ℤ)
    {U V : X.affineOpens} (h : U ≤ V) :
    localMul I a b U = localMul I a b V ≫
      restriction (Blowup.ReesGluing.twistGluingData I (a + b))
        (Blowup.reesRealization I) h := by
  sorry

/-- Multiplication on all integer twists, constructed by the equalizer universal property. -/
def mulHom (a b : ℤ) : twist I a ⊗ twist I b ⟶ twist I (a + b) :=
  lift (Blowup.ReesGluing.twistGluingData I (a + b)) (Blowup.reesRealization I)
    (localMul I a b) (localMul_restriction I a b)

set_option maxHeartbeats 800000 in
/-- Evaluation of global multiplication is the prescribed affine fraction multiplication. -/
@[reassoc (attr := simp)]
theorem mulHom_evaluation (a b : ℤ) (U : X.affineOpens) :
    mulHom I a b ≫ evaluation (Blowup.ReesGluing.twistGluingData I (a + b))
      (Blowup.reesRealization I) U = localMul I a b U :=
  lift_evaluation (Blowup.ReesGluing.twistGluingData I (a + b)) (Blowup.reesRealization I)
    (localMul I a b) (localMul_restriction I a b) U

/-- The descended unit on an arbitrary open. -/
def one (U : (Blowup.reesScheme I).Opensᵒᵖ) : (twist I 0).val.obj U :=
  ((unitHom I).val.app U).hom
    (show (SheafOfModules.unit (Blowup.reesScheme I).ringCatSheaf).val.obj U from
      (1 : (Blowup.reesScheme I).ringCatSheaf.obj.obj U))

/-- The descended bilinear multiplication on arbitrary local sections. -/
def mul (U : (Blowup.reesScheme I).Opensᵒᵖ) (a b : ℤ) :=
  (SectionBilinearMap.ofHom (mulHom I a b)).app U

/-- Naturality of the unit follows from the assembled sheaf morphism. -/
theorem one_naturality {U V : (Blowup.reesScheme I).Opensᵒᵖ} (f : U ⟶ V) :
    ((twist I 0).val.map f).hom (one I U) = one I V := by
  have h := ConcreteCategory.congr_hom ((unitHom I).val.naturality f)
    (show (SheafOfModules.unit (Blowup.reesScheme I).ringCatSheaf).val.obj U from
      (1 : (Blowup.reesScheme I).ringCatSheaf.obj.obj U))
  change ((unitHom I).val.app V).hom
      (((Blowup.reesScheme I).ringCatSheaf.obj.map f).hom 1) =
    ((twist I 0).val.map f).hom (((unitHom I).val.app U).hom
      (1 : (Blowup.reesScheme I).ringCatSheaf.obj.obj U)) at h
  rw [map_one] at h
  exact h.symm

/-- Naturality of multiplication is supplied by the bilinear tensor universal property. -/
theorem mul_naturality {U V : (Blowup.reesScheme I).Opensᵒᵖ} (f : U ⟶ V)
    (a b : ℤ) (x : (twist I a).val.obj U) (y : (twist I b).val.obj U) :
    ((twist I (a + b)).val.map f).hom (mul I U a b x y) =
      mul I V a b (((twist I a).val.map f).hom x) (((twist I b).val.map f).hom y) :=
  (SectionBilinearMap.ofHom (mulHom I a b)).naturality f x y

/-- Associativity and the two unit laws for the explicitly descended operations.
These are laws about the specified data, not existence of an algebra structure. -/
theorem algebra_laws (I : X.IdealSheafData) :
    (∀ (U : (Blowup.reesScheme I).Opensᵒᵖ) (a b c : ℤ)
      (x : (twist I a).val.obj U) (y : (twist I b).val.obj U) (z : (twist I c).val.obj U),
      HEq (mul I U (a + b) c (mul I U a b x y) z)
        (mul I U a (b + c) x (mul I U b c y z))) ∧
    (∀ (U : (Blowup.reesScheme I).Opensᵒᵖ) (a : ℤ) (x : (twist I a).val.obj U),
      HEq (mul I U 0 a (one I U) x) x) ∧
    (∀ (U : (Blowup.reesScheme I).Opensᵒᵖ) (a : ℤ) (x : (twist I a).val.obj U),
      HEq (mul I U a 0 x (one I U)) x) := by
  sorry

/-- The integral graded algebra on the existing Rees space; no twist data are supplied by users. -/
def twistAlgebra : GradedAlgebraSheaf.{u, u} (Blowup.reesScheme I).sheaf where
  obj := twist I
  one := one I
  mul := mul I
  map_one := one_naturality I
  map_mul := mul_naturality I
  mul_assoc := (algebra_laws I).1
  one_mul := (algebra_laws I).2.1
  mul_one := (algebra_laws I).2.2

@[simp] theorem twistAlgebra_obj (n : ℤ) : twistAlgebra I n = twist I n := rfl

/-- The fixed chart comparison preserves the descended fraction unit. -/
theorem chartIso_map_one (I : X.IdealSheafData) (U : X.affineOpens)
    (V : ((Blowup.reesπ I ⁻¹ᵁ (U : X.Opens)).toScheme.Opens)ᵒᵖ) :
    ((((chartIso I U 0).hom).app V.unop).hom)
        ((sourcePresentation I U).actualOne (chart I U).hom V) =
      Scheme.RelativeProjTwist.restrictedOne (Blowup.reesπ I) (twistAlgebra I) U V := by
  sorry

/-- The fixed chart comparison preserves products for all integer degrees,
including negative degrees, on every open of the chart. -/
theorem chartIso_map_mul (I : X.IdealSheafData) (U : X.affineOpens)
    (V : ((Blowup.reesπ I ⁻¹ᵁ (U : X.Opens)).toScheme.Opens)ᵒᵖ) (a b : ℤ)
    (x : Γ((Scheme.Modules.pullback (chart I U).hom).obj
      ((sourcePresentation I U).actualTwist a), V.unop))
    (y : Γ((Scheme.Modules.pullback (chart I U).hom).obj
      ((sourcePresentation I U).actualTwist b), V.unop)) :
    ((((chartIso I U (a + b)).hom).app V.unop).hom)
        ((sourcePresentation I U).actualMul (chart I U).hom V a b x y) =
      Scheme.RelativeProjTwist.restrictedMul (Blowup.reesπ I) (twistAlgebra I) U V a b
        ((((chartIso I U a).hom).app V.unop).hom x)
        ((((chartIso I U b).hom).app V.unop).hom y) := by
  sorry

/-- The standard integral graded-algebra chart comparison for the native Rees blowup.
Its isomorphisms are the fixed `affineIso`, transported through the explicit scalar comparison. -/
def chartComparison (U : X.affineOpens) :
    Scheme.RelativeProjTwist.ChartComparison
      (fun U : X.affineOpens ↦ ReesAlgebra.Grading.grade (I.ideal U))
      (sourcePresentation I) (Blowup.reesπ I) (twistAlgebra I) U (chart I U) where
  iso := chartIso I U
  map_one := chartIso_map_one I U
  map_mul := chartIso_map_mul I U

/-! ## The canonical nonnegative Rees section map -/

/-- The prescribed affine section map: form the homogeneous Rees monomial, then
use the actual chart section and the fixed descent comparison. -/
def affinePsiSection (U : X.affineOpens) (n : ℕ)
    (s : (Scheme.IdealSheafData.reesAlgebraObj I (n : ℤ)).val.obj
      (Opposite.op (U : X.Opens))) :
    Γ((pushforward (Blowup.reesπ I)).obj (twist I (n : ℤ)), (U : X.Opens)) :=
  affineSectionComparison I U n (Scheme.IdealSheafData.reesSectionsGradeEquiv I n U s)

set_option maxHeartbeats 1600000 in
/-- Additivity of the specified homogeneous-section construction. -/
theorem affinePsiSection_add (I : X.IdealSheafData) (U : X.affineOpens) (n : ℕ)
    (s t : (Scheme.IdealSheafData.reesAlgebraObj I (n : ℤ)).val.obj
      (Opposite.op (U : X.Opens))) :
    affinePsiSection I U n (s + t) =
      affinePsiSection I U n s + affinePsiSection I U n t := by
  have hc (a b : ReesAlgebra.Grading.grade (I.ideal U) n) :
      chartSection I U n (a + b) = chartSection I U n a + chartSection I U n b := by
    dsimp only [chartSection]
    exact (Proj.AssociatedModule.degreeZeroToGlobalSections
      (ReesAlgebra.Grading.grade (I.ideal U))
      (GradedModule.shiftGrading
        (DirectSum.Decomposition.natToIntGrading
          (ReesAlgebra.Grading.grade (I.ideal U))) (n : ℤ))).map_add
      ⟨a.1, by simpa using a.2⟩ ⟨b.1, by simpa using b.2⟩
  have ht {V W : (Blowup.reesScheme I).Opens} (h : V = W)
      (a b : Γ(twist I (n : ℤ), V)) :
      Eq.mp (congrArg (fun Z : (Blowup.reesScheme I).Opens ↦
          (Γ(twist I (n : ℤ), Z) : Type u)) h) (a + b) =
        Eq.mp (congrArg (fun Z : (Blowup.reesScheme I).Opens ↦
          (Γ(twist I (n : ℤ), Z) : Type u)) h) a +
        Eq.mp (congrArg (fun Z : (Blowup.reesScheme I).Opens ↦
          (Γ(twist I (n : ℤ), Z) : Type u)) h) b := by
    cases h
    rfl
  unfold affinePsiSection
  rw [map_add]
  unfold affineSectionComparison
  rw [hc, map_add, map_add, map_add]
  exact ht (by simp) _ _

set_option maxHeartbeats 1600000 in
/-- The structural map of a Rees chart acts by its canonical degree-zero scalars. -/
theorem affineChart_scalarMap (U : X.affineOpens) :
    (U : X.Opens).topIso.inv ≫ (Blowup.ReesGluing.toAffineOpen I U).appTop =
      CommRingCat.ofHom ((Proj.AssociatedModule.degreeZeroRingHom
        (ReesAlgebra.Grading.grade (I.ideal U))).comp
          (ReesAlgebra.Grading.zeroAlgebraMap (I.ideal U))) := by
  simp only [Blowup.ReesGluing.toAffineOpen, Scheme.Hom.comp_appTop,
    IsAffineOpen.isoSpec_inv_appTop, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

set_option maxHeartbeats 3200000 in
/-- The chart comparison is linear over the base section ring, acting on the target
through the fixed Rees projection. -/
theorem affineSectionComparison_smul (U : X.affineOpens) (n : ℕ)
    (r : Γ(X, U)) (a : ReesAlgebra.Grading.grade (I.ideal U) n) :
    affineSectionComparison I U n (r • a) = r • affineSectionComparison I U n a := by
  have hp {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Modules)
      (a : Γ(Z, ⊤)) (b : Γ(F, ⊤)) :
      (globalSectionsPullback f F).hom (a • b) =
        f.appTop a • (globalSectionsPullback f F).hom b :=
    (((pullbackPushforwardAdjunction f).unit.app F).val.app (Opposite.op ⊤)).hom.map_smul a b
  have hg {Y : Scheme.{u}} {F G : Y.Modules} (f : F ⟶ G)
      (a : Γ(Y, ⊤)) (b : Γ(F, ⊤)) :
      (globalSectionsMap f).hom (a • b) = a • (globalSectionsMap f).hom b :=
    (f.val.app (Opposite.op ⊤)).hom.map_smul a b
  have ht {V W : (Blowup.reesScheme I).Opens} (h : V = W)
      (a : Γ(Blowup.reesScheme I, V)) (b : Γ(twist I (n : ℤ), V)) :
      Eq.mp (congrArg (fun Z : (Blowup.reesScheme I).Opens ↦
        (Γ(twist I (n : ℤ), Z) : Type u)) h) (a • b) =
      Eq.mp (congrArg (fun Z : (Blowup.reesScheme I).Opens ↦
        (Γ(Blowup.reesScheme I, Z) : Type u)) h) a •
      Eq.mp (congrArg (fun Z : (Blowup.reesScheme I).Opens ↦
        (Γ(twist I (n : ℤ), Z) : Type u)) h) b := by
    cases h
    rfl
  have hc {V W : (Blowup.reesScheme I).Opens} (h : V = W)
      (a : Γ(Blowup.reesScheme I, V)) :
      Eq.mp (congrArg (fun Z : (Blowup.reesScheme I).Opens ↦
        (Γ(Blowup.reesScheme I, Z) : Type u)) h) a =
      (Blowup.reesScheme I).presheaf.map (eqToHom h.symm).op a := by
    cases h
    simp
  have hr : CommRingCat.ofHom ((Proj.AssociatedModule.degreeZeroRingHom
      (ReesAlgebra.Grading.grade (I.ideal U))).comp
        (ReesAlgebra.Grading.zeroAlgebraMap (I.ideal U))) ≫
      (chart I U).hom.appTop ≫
        (Blowup.reesπ I ⁻¹ᵁ (U : X.Opens)).topIso.hom =
      (Blowup.reesπ I).app (U : X.Opens) := by
    have hover : (chart I U).hom ≫ Blowup.ReesGluing.toAffineOpen I U =
        Blowup.reesπ I ∣_ (U : X.Opens) :=
      Blowup.reesAffineOpenIso_hom_over I U
    rw [← affineChart_scalarMap I U, Category.assoc, ← Scheme.Hom.comp_appTop_assoc, hover]
    simpa [Scheme.Opens.topIso] using
      (Scheme.Hom.appLE_eq_app (Blowup.reesπ I) (U := (U : X.Opens)))
  unfold affineSectionComparison
  rw [chartSection_smul, hp, hg, smul_restrictAppIso_hom_apply]
  simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
  have hopen : (Blowup.reesπ I ⁻¹ᵁ (U : X.Opens)).ι ''ᵁ ⊤ =
      Blowup.reesπ I ⁻¹ᵁ (U : X.Opens) := by simp
  rw [ht hopen, hc hopen]
  change ((CommRingCat.ofHom ((Proj.AssociatedModule.degreeZeroRingHom
      (ReesAlgebra.Grading.grade (I.ideal U))).comp
        (ReesAlgebra.Grading.zeroAlgebraMap (I.ideal U))) ≫
      (chart I U).hom.appTop ≫
        (Blowup.reesπ I ⁻¹ᵁ (U : X.Opens)).topIso.hom) r) •
      (_ : Γ(twist I (n : ℤ), Blowup.reesπ I ⁻¹ᵁ (U : X.Opens))) =
      (Blowup.reesπ I).app (U : X.Opens) r •
        (_ : Γ(twist I (n : ℤ), Blowup.reesπ I ⁻¹ᵁ (U : X.Opens)))
  rw [hr]

set_option maxHeartbeats 1600000 in
/-- Linearity is over the base section ring; on the target this is the scalar
structure of pushforward along the fixed Rees projection. -/
theorem affinePsiSection_smul (I : X.IdealSheafData) (U : X.affineOpens) (n : ℕ)
    (r : Γ(X, U))
    (s : (Scheme.IdealSheafData.reesAlgebraObj I (n : ℤ)).val.obj
      (Opposite.op (U : X.Opens))) :
    affinePsiSection I U n (r • s) = r • affinePsiSection I U n s := by
  unfold affinePsiSection
  rw [_root_.map_smul, affineSectionComparison_smul]

/-- The actual affine map, bundled using only its additive and scalar laws. -/
def affinePsi (U : X.affineOpens) (n : ℕ) :
    (Scheme.IdealSheafData.reesAlgebraObj I (n : ℤ)).val.obj
        (Opposite.op (U : X.Opens)) →ₗ[Γ(X, U)]
      Γ((pushforward (Blowup.reesπ I)).obj (twist I (n : ℤ)), (U : X.Opens)) where
  toFun := affinePsiSection I U n
  map_add' := affinePsiSection_add I U n
  map_smul' := affinePsiSection_smul I U n

/-- Restriction of the prescribed affine section maps. The target restriction is
that of the actual pushforward module, so the inverse-image opens are fixed. -/
theorem affinePsi_restriction (I : X.IdealSheafData) (n : ℕ)
    (U V : X.affineOpens) (i : (U : X.Opens) ⟶ (V : X.Opens))
    (s : (Scheme.IdealSheafData.reesAlgebraObj I (n : ℤ)).val.obj
      (Opposite.op (V : X.Opens))) :
    affinePsi I U n
        ((Scheme.IdealSheafData.reesAlgebraObj I (n : ℤ)).presheaf.map i.op s) =
      ((pushforward (Blowup.reesπ I)).obj (twist I (n : ℤ))).presheaf.map i.op
        (affinePsi I V n s) := by
  sorry

variable [I.toModule.IsQuasicoherent]

/-- The nonnegative degree component of the canonical Rees psi, extended from
its prescribed linear maps on every affine open. -/
def psiHom (n : ℕ) :
    (Scheme.IdealSheafData.reesAlgebra I).obj (n : ℤ) ⟶
      (pushforward (Blowup.reesπ I)).obj (twist I (n : ℤ)) :=
  Scheme.Modules.Hom.ofAffineBasisSections (fun U ↦ affinePsi I U n)
    (affinePsi_restriction I n)

/-- On every affine open and every source section, the affine-basis extension is
exactly the chart section of its canonical homogeneous Rees element. -/
@[simp] theorem psiHom_app (n : ℕ) (U : X.affineOpens)
    (s : ((Scheme.IdealSheafData.reesAlgebra I).obj (n : ℤ)).val.obj
      (Opposite.op (U : X.Opens))) :
    (Scheme.Modules.Hom.app (psiHom I n) (U : X.Opens)).hom s =
      affineSectionComparison I U n (Scheme.IdealSheafData.reesSectionsGradeEquiv I n U s) :=
  Scheme.Modules.Hom.ofAffineBasisSections_app_apply
    (fun V ↦ affinePsi I V n) (affinePsi_restriction I n) U s

/-- Restriction commutes with psi on arbitrary base opens. -/
theorem psiHom_restriction (n : ℕ) {U V : X.Opens}
    (i : U ⟶ V) (s : Γ((Scheme.IdealSheafData.reesAlgebra I).obj (n : ℤ), V)) :
    (Scheme.Modules.Hom.app (psiHom I n) U).hom
        ((Scheme.IdealSheafData.reesAlgebraObj I (n : ℤ)).presheaf.map i.op s) =
      ((pushforward (Blowup.reesπ I)).obj (twist I (n : ℤ))).presheaf.map i.op
        ((Scheme.Modules.Hom.app (psiHom I n) V).hom s) :=
  ConcreteCategory.congr_hom ((psiHom I n).val.naturality i.op) s

/-- The canonical chart formula satisfies the restriction square on every pair
of nested affine opens and every source section. -/
theorem affineSectionComparison_restriction (n : ℕ) (U V : X.affineOpens)
    (i : (U : X.Opens) ⟶ (V : X.Opens))
    (s : ((Scheme.IdealSheafData.reesAlgebra I).obj (n : ℤ)).val.obj
      (Opposite.op (V : X.Opens))) :
    affineSectionComparison I U n (Scheme.IdealSheafData.reesSectionsGradeEquiv I n U
        ((Scheme.IdealSheafData.reesAlgebraObj I (n : ℤ)).presheaf.map i.op s)) =
      ((pushforward (Blowup.reesπ I)).obj (twist I (n : ℤ))).presheaf.map i.op
        (affineSectionComparison I V n
          (Scheme.IdealSheafData.reesSectionsGradeEquiv I n V s)) :=
  affinePsi_restriction I n U V i s

/-- The specified section map preserves the descended fraction unit. -/
theorem psiHom_map_one (I : X.IdealSheafData) [I.toModule.IsQuasicoherent]
    (U : X.Opens) :
    (Scheme.Modules.Hom.app (psiHom I 0) U).hom
        ((Scheme.IdealSheafData.reesAlgebra I).one (Opposite.op U)) =
      Scheme.RelativeProjTwist.pushforwardOne (Blowup.reesπ I) (twistAlgebra I) U := by
  sorry

/-- The specified section maps preserve homogeneous multiplication. -/
theorem psiHom_map_mul (I : X.IdealSheafData) [I.toModule.IsQuasicoherent]
    (U : X.Opens) (i j : ℕ)
    (s : Γ((Scheme.IdealSheafData.reesAlgebra I).obj (i : ℤ), U))
    (t : Γ((Scheme.IdealSheafData.reesAlgebra I).obj (j : ℤ), U)) :
    (Scheme.Modules.Hom.app (psiHom I (i + j)) U).hom
        (Scheme.RelativeProjTwist.natMul (Scheme.IdealSheafData.reesAlgebra I) U i j s t) =
      Scheme.RelativeProjTwist.pushforwardMul (Blowup.reesπ I) (twistAlgebra I) U i j
        ((Scheme.Modules.Hom.app (psiHom I i) U).hom s)
        ((Scheme.Modules.Hom.app (psiHom I j) U).hom t) := by
  sorry

/-- The canonical nonnegative graded-algebra map to the native Rees twists.
All components are affine-basis extensions of the explicit section formula. -/
def psi : Scheme.RelativeProjTwist.Hom (Scheme.IdealSheafData.reesAlgebra I)
    (Blowup.reesπ I) (twistAlgebra I) where
  hom := psiHom I
  map_one := psiHom_map_one I
  map_mul := psiHom_map_mul I

@[simp] theorem psi_hom (n : ℕ) : (psi I).hom n = psiHom I n := rfl

set_option maxHeartbeats 1600000 in
/-- The standard affine diagram: psi is the homogeneous section map followed by
pullback and the specified integral chart comparison. -/
theorem psi_commutes (U : X.affineOpens) (n : ℕ)
    (s : Γ((Scheme.IdealSheafData.reesAlgebra I).obj (n : ℤ), (U : X.Opens))) :
    (Scheme.Modules.Hom.app ((psi I).hom n) (U : X.Opens)).hom s =
      Scheme.RelativeProjTwist.sectionComparison
        (fun U : X.affineOpens ↦ ReesAlgebra.Grading.grade (I.ideal U))
        (sourcePresentation I) (twistAlgebra I) U n (chart I U)
        ((chartComparison I U).iso (n : ℤ))
        (((sourcePresentation I U).actualSectionMap n).hom
          (Scheme.IdealSheafData.reesSectionsGradeEquiv I n U s)) := by
  refine (psiHom_app I n U s).trans ?_
  have hn := ConcreteCategory.congr_hom
    (congrArg (fun f ↦ f.val.app (Opposite.op ⊤))
      ((pullbackPushforwardAdjunction (chart I U).hom).unit.naturality
        (sourcePresentationTwistIso I U (n : ℤ)).hom))
      (((sourcePresentation I U).actualSectionMap n).hom
        (Scheme.IdealSheafData.reesSectionsGradeEquiv I n U s))
  have h := (congrArg
    (globalSectionsPullback (chart I U).hom (chartTwist I U (n : ℤ))).hom
    (sourcePresentationTwistIso_section I U n _)).symm.trans hn
  dsimp only [Scheme.RelativeProjTwist.sectionComparison, affineSectionComparison,
    chartComparison, chartIso, Iso.trans_hom, Functor.mapIso_hom]
  exact congrArg (fun x : Γ((Scheme.Modules.pullback (chart I U).hom).obj
      (chartTwist I U (n : ℤ)), ⊤) ↦
    Eq.mp (congrArg (fun V : (Blowup.reesScheme I).Opens ↦
      (Γ(twist I (n : ℤ), V) : Type u)) (by simp))
      ((Scheme.Modules.restrictAppIso
          (Blowup.reesπ I ⁻¹ᵁ (U : X.Opens)).ι (twist I (n : ℤ)) ⊤).hom
        ((globalSectionsMap (affineIso I U (n : ℤ)).hom).hom x))) h

end AlgebraicGeometry.Blowup.ReesTwists
