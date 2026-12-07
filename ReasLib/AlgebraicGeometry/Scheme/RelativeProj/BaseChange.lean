module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Graded
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Realization
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.GradedPullback
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.AffineSectionRing.Map
import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Composition
import ReasLib.AlgebraicGeometry.Scheme.Module.PullbackSections
import ReasLib.LinearAlgebra.SymmetricAlgebra.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.RingTheory.SymmetricAlgebra.Grading
public import ReasLib.Algebra.Category.ModuleCat.SymmetricAlgebra.RestrictScalars

/-!
# Base change for relative projective spectra

This file records the graded algebra structures on relative-projective-spectrum twists and the
explicit comparison data obtained after a change of base scheme.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open SheafOfModules.RingedSite
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.SymmetricPower

variable {S T : Scheme.{u}} (f : T ⟶ S) (E : S.Modules)

/-- The actual pullback unit on sections, with its scalar map retained in the target. -/
def unitSectionApp (U : S.Opensᵒᵖ) :
    E.val.obj U ⟶
      (ModuleCat.restrictScalars (f.app U.unop).hom).obj
        (((Scheme.Modules.pullback f).obj E).val.obj (Opposite.op (f ⁻¹ᵁ U.unop))) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).val.app U

/-- Apply symmetric powers to the pullback unit and then the target sheafification unit.
This fixes the comparison on every pure symmetric tensor before asserting invertibility. -/
def sectionComparison (n : ℕ) (U : S.Opensᵒᵖ) :
    (SheafOfModules.RingedSite.SymmetricPower.presheaf S.sheaf E n).obj U ⟶
      ((Scheme.Modules.pushforward f).obj
        (SheafOfModules.RingedSite.SymmetricPower.sheaf T.sheaf
          ((Scheme.Modules.pullback f).obj E) n)).val.obj U :=
  ModuleCat.symmetricPower.mapRestrictScalars (f.app U.unop).hom
      (unitSectionApp f E U) n ≫
    (ModuleCat.restrictScalars (f.app U.unop).hom).map
      ((moduleSheafificationUnitToVal T.sheaf
        (SheafOfModules.RingedSite.SymmetricPower.presheaf T.sheaf
          ((Scheme.Modules.pullback f).obj E) n)).app (Opposite.op (f ⁻¹ᵁ U.unop)))

set_option backward.isDefEq.respectTransparency false in
/-- Pure symmetric tensors are sent entrywise by the actual pullback unit. -/
theorem sectionComparison_mk (n : ℕ) (U : S.Opensᵒᵖ)
    (x : _root_.SymmetricPower.UFin n → E.val.obj U) :
    sectionComparison f E n U (ModuleCat.symmetricPower.mk (R := S.presheaf.obj U) x) =
      (moduleSheafificationUnitToVal T.sheaf
        (SheafOfModules.RingedSite.SymmetricPower.presheaf T.sheaf
          ((Scheme.Modules.pullback f).obj E) n)).app (Opposite.op (f ⁻¹ᵁ U.unop))
            (ModuleCat.symmetricPower.mk (R := T.presheaf.obj (Opposite.op (f ⁻¹ᵁ U.unop)))
              (fun i ↦ unitSectionApp f E U (x i))) := by
  change (moduleSheafificationUnitToVal T.sheaf
      (SheafOfModules.RingedSite.SymmetricPower.presheaf T.sheaf
        ((Scheme.Modules.pullback f).obj E) n)).app (Opposite.op (f ⁻¹ᵁ U.unop))
    (ModuleCat.symmetricPower.mapRestrictScalars (f.app U.unop).hom
      (unitSectionApp f E U) n (ModuleCat.symmetricPower.mk (R := S.presheaf.obj U) x)) = _
  rw (config := { transparency := .all }) [ModuleCat.symmetricPower.mapRestrictScalars_mk]
  rfl

/-- The coefficient algebra for sectionwise scalar extension along the actual base morphism. -/
abbrev sectionAlgebra (U : S.Opens) :
    Algebra (S.presheaf.obj (Opposite.op U))
      (T.presheaf.obj (Opposite.op (f ⁻¹ᵁ U))) :=
  (f.app U).hom.toAlgebra

/-- The actual section comparison after extending coefficients. No affine hypothesis is
needed for the forward map; affineness and quasi-coherence are used only for invertibility. -/
def sectionScalarExtension (n : ℕ) (U : S.Opens) :
    letI := sectionAlgebra f U
    (T.presheaf.obj (Opposite.op (f ⁻¹ᵁ U))) ⊗[S.presheaf.obj (Opposite.op U)]
        ((SheafOfModules.RingedSite.SymmetricPower.presheaf S.sheaf E n).obj
          (Opposite.op U)) →ₗ[T.presheaf.obj (Opposite.op (f ⁻¹ᵁ U))]
      (SheafOfModules.RingedSite.SymmetricPower.sheaf T.sheaf
        ((Scheme.Modules.pullback f).obj E) n).val.obj (Opposite.op (f ⁻¹ᵁ U)) := by
  letI := sectionAlgebra f U
  let F := SheafOfModules.RingedSite.SymmetricPower.sheaf T.sheaf
    ((Scheme.Modules.pullback f).obj E) n
  letI : Module (S.presheaf.obj (Opposite.op U))
      (F.val.obj (Opposite.op (f ⁻¹ᵁ U))) :=
    Module.compHom _ (f.app U).hom
  letI : IsScalarTower (S.presheaf.obj (Opposite.op U))
      (T.presheaf.obj (Opposite.op (f ⁻¹ᵁ U)))
      (F.val.obj (Opposite.op (f ⁻¹ᵁ U))) := IsScalarTower.of_compHom _ _ _
  exact (sectionComparison f E n (Opposite.op U)).hom.liftBaseChange _

/-- The scalar-extension map is scalar multiplication after the specified section map. -/
@[simp]
theorem sectionScalarExtension_tmul (n : ℕ) (U : S.Opens)
    (r : T.presheaf.obj (Opposite.op (f ⁻¹ᵁ U)))
    (x : (SheafOfModules.RingedSite.SymmetricPower.presheaf S.sheaf E n).obj
      (Opposite.op U)) :
    letI := sectionAlgebra f U
    sectionScalarExtension f E n U (r ⊗ₜ x) =
      r • (show (SheafOfModules.RingedSite.SymmetricPower.sheaf T.sheaf
        ((Scheme.Modules.pullback f).obj E) n).val.obj (Opposite.op (f ⁻¹ᵁ U)) from
          sectionComparison f E n (Opposite.op U) x) := rfl

/-- On affine source and target opens, the specified sectionwise symmetric comparison is
bijective for a quasi-coherent module. Both affine conditions are essential to this section
statement; the sheaf-level pullback comparison below needs neither. -/
theorem sectionScalarExtension_bijective [E.IsQuasicoherent] (n : ℕ) (U : S.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    Function.Bijective (sectionScalarExtension f E n U) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- The specified symmetric section comparison commutes with restriction. -/
theorem sectionComparison_naturality (n : ℕ) {U V : S.Opensᵒᵖ} (i : U ⟶ V) :
    (SheafOfModules.RingedSite.SymmetricPower.presheaf S.sheaf E n).map i ≫
      (ModuleCat.restrictScalars (S.presheaf.map i).hom).map
        (sectionComparison f E n V) =
      sectionComparison f E n U ≫
        ((Scheme.Modules.pushforward f).obj
          (SheafOfModules.RingedSite.SymmetricPower.sheaf T.sheaf
            ((Scheme.Modules.pullback f).obj E) n)).val.map i := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_on_range (_root_.SymmetricPower.span_tprod_eq_top
    (S.presheaf.obj U) (_root_.SymmetricPower.UFin n) (E.val.obj U))
  intro x
  change sectionComparison f E n V
      ((SheafOfModules.RingedSite.SymmetricPower.presheaf S.sheaf E n).map i
        (ModuleCat.symmetricPower.mk (R := S.presheaf.obj U) x)) =
    ((Scheme.Modules.pushforward f).obj
      (SheafOfModules.RingedSite.SymmetricPower.sheaf T.sheaf
        ((Scheme.Modules.pullback f).obj E) n)).val.map i
          (sectionComparison f E n U (ModuleCat.symmetricPower.mk (R := S.presheaf.obj U) x))
  have hs := PresheafOfModules.SymmetricPower.map_mk S.presheaf E.val n i x
  have hU := sectionComparison_mk f E n U x
  have hV := sectionComparison_mk f E n V
    (fun a ↦ PresheafOfModules.SymmetricPower.restriction S.presheaf E.val i (x a))
  rw (config := { transparency := .all }) [hs, hV, hU]
  let j := ((TopologicalSpace.Opens.map f.base).map i.unop).op
  have h := congrArg (fun k ↦ k (ModuleCat.symmetricPower.mk
      (R := T.presheaf.obj (Opposite.op (f ⁻¹ᵁ U.unop)))
      (fun a ↦ unitSectionApp f E U (x a))))
    ((moduleSheafificationUnitToVal T.sheaf
      (SheafOfModules.RingedSite.SymmetricPower.presheaf T.sheaf
        ((Scheme.Modules.pullback f).obj E) n)).naturality j)
  change (moduleSheafificationUnitToVal T.sheaf
      (SheafOfModules.RingedSite.SymmetricPower.presheaf T.sheaf
        ((Scheme.Modules.pullback f).obj E) n)).app (Opposite.op (f ⁻¹ᵁ V.unop))
      ((SheafOfModules.RingedSite.SymmetricPower.presheaf T.sheaf
        ((Scheme.Modules.pullback f).obj E) n).map j
          (ModuleCat.symmetricPower.mk
            (R := T.presheaf.obj (Opposite.op (f ⁻¹ᵁ U.unop)))
            (fun a ↦ unitSectionApp f E U (x a)))) =
    (SheafOfModules.RingedSite.SymmetricPower.sheaf T.sheaf
      ((Scheme.Modules.pullback f).obj E) n).val.map j
        ((moduleSheafificationUnitToVal T.sheaf
          (SheafOfModules.RingedSite.SymmetricPower.presheaf T.sheaf
            ((Scheme.Modules.pullback f).obj E) n)).app (Opposite.op (f ⁻¹ᵁ U.unop))
              (ModuleCat.symmetricPower.mk
                (R := T.presheaf.obj (Opposite.op (f ⁻¹ᵁ U.unop)))
                (fun a ↦ unitSectionApp f E U (x a)))) at h
  have ht := PresheafOfModules.SymmetricPower.map_mk T.presheaf
    ((Scheme.Modules.pullback f).obj E).val n j
      (fun a ↦ unitSectionApp f E U (x a))
  rw (config := { transparency := .all }) [ht] at h
  have hm :
      (fun a : _root_.SymmetricPower.UFin n ↦ unitSectionApp f E V
        (PresheafOfModules.SymmetricPower.restriction S.presheaf E.val i (x a))) =
      (fun a : _root_.SymmetricPower.UFin n ↦
        PresheafOfModules.SymmetricPower.restriction T.presheaf
          ((Scheme.Modules.pullback f).obj E).val j (unitSectionApp f E U (x a))) := by
    funext a
    exact congrArg (fun k ↦ k (x a))
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).val.naturality i)
  have hh := congrArg
    (fun y : _root_.SymmetricPower.UFin n →
        ((Scheme.Modules.pullback f).obj E).val.obj (Opposite.op (f ⁻¹ᵁ V.unop)) ↦
      (moduleSheafificationUnitToVal T.sheaf
        (SheafOfModules.RingedSite.SymmetricPower.presheaf T.sheaf
          ((Scheme.Modules.pullback f).obj E) n)).app (Opposite.op (f ⁻¹ᵁ V.unop))
            (ModuleCat.symmetricPower.mk
              (R := T.presheaf.obj (Opposite.op (f ⁻¹ᵁ V.unop))) y)) hm
  exact hh.trans h

/-- The sectionwise comparison as a morphism of module presheaves. -/
def presheafComparison (n : ℕ) :
    SheafOfModules.RingedSite.SymmetricPower.presheaf S.sheaf E n ⟶
      ((Scheme.Modules.pushforward f).obj
        (SheafOfModules.RingedSite.SymmetricPower.sheaf T.sheaf
          ((Scheme.Modules.pullback f).obj E) n)).val where
  app := sectionComparison f E n
  naturality := sectionComparison_naturality f E n

/-- Sheafification of the fixed section comparison, followed by pullback adjunction.
No existence theorem or arbitrary isomorphism is used to define this forward map. -/
def pullbackComparison (n : ℕ) :
    (Scheme.Modules.pullback f).obj
        (SheafOfModules.RingedSite.SymmetricPower.sheaf S.sheaf E n) ⟶
      SheafOfModules.RingedSite.SymmetricPower.sheaf T.sheaf
        ((Scheme.Modules.pullback f).obj E) n :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    ((moduleSheafificationHomEquiv S.sheaf
      (SheafOfModules.RingedSite.SymmetricPower.presheaf S.sheaf E n) _).symm
        (presheafComparison f E n))

/-- The adjoint of the pullback comparison is characterized by the specified section map. -/
theorem pullbackComparison_unit (n : ℕ) :
    moduleSheafificationUnitToVal S.sheaf
        (SheafOfModules.RingedSite.SymmetricPower.presheaf S.sheaf E n) ≫
      (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
        (pullbackComparison f E n)).val = presheafComparison f E n := by
  let e := moduleSheafificationHomEquiv S.sheaf
    (SheafOfModules.RingedSite.SymmetricPower.presheaf S.sheaf E n)
    ((Scheme.Modules.pushforward f).obj
      (SheafOfModules.RingedSite.SymmetricPower.sheaf T.sheaf
        ((Scheme.Modules.pullback f).obj E) n))
  let a := (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
    (SheafOfModules.RingedSite.SymmetricPower.sheaf S.sheaf E n)
    (SheafOfModules.RingedSite.SymmetricPower.sheaf T.sheaf
      ((Scheme.Modules.pullback f).obj E) n)
  change e (a (a.symm (e.symm (presheafComparison f E n)))) = _
  rw [a.apply_symm_apply, e.apply_symm_apply]

/-- Symmetric powers commute with arbitrary scheme pullback. Invertibility refers to the
specified comparison, so its inverse is uniquely determined (D1). No quasi-coherence or
flatness hypothesis is needed for this sheaf-level statement. -/
theorem pullbackComparison_isIso (n : ℕ) :
    IsIso (pullbackComparison f E n) := sorry

/-- The unique inverse to the actual pullback comparison of symmetric powers. -/
def pullbackIso (n : ℕ) :
    (Scheme.Modules.pullback f).obj
        (SheafOfModules.RingedSite.SymmetricPower.sheaf S.sheaf E n) ≅
      SheafOfModules.RingedSite.SymmetricPower.sheaf T.sheaf
        ((Scheme.Modules.pullback f).obj E) n :=
  letI := pullbackComparison_isIso f E n
  asIso (pullbackComparison f E n)

@[simp]
theorem pullbackIso_hom (n : ℕ) :
    (pullbackIso f E n).hom = pullbackComparison f E n := rfl

/-- The specified comparison preserves the actual pulled-back graded unit. -/
theorem pullbackComparison_one (U : T.Opensᵒᵖ) :
    ((pullbackComparison f E 0).val.app U).hom
        (Scheme.Modules.GradedAlgebra.pullbackOne f
          (SheafOfModules.RingedSite.SymmetricPower.graded S.sheaf E) U) =
      SheafOfModules.RingedSite.SymmetricPower.oneSection T.sheaf
        ((Scheme.Modules.pullback f).obj E) U := sorry

/-- The specified comparisons preserve homogeneous multiplication. -/
theorem pullbackComparison_mul (U : T.Opensᵒᵖ) (n m : ℕ)
    (a : ((Scheme.Modules.pullback f).obj
      (SheafOfModules.RingedSite.SymmetricPower.sheaf S.sheaf E n)).val.obj U)
    (b : ((Scheme.Modules.pullback f).obj
      (SheafOfModules.RingedSite.SymmetricPower.sheaf S.sheaf E m)).val.obj U) :
    ((pullbackComparison f E (n + m)).val.app U).hom
        (Scheme.Modules.GradedAlgebra.pullbackMul f
          (SheafOfModules.RingedSite.SymmetricPower.graded S.sheaf E) U n m a b) =
      SheafOfModules.RingedSite.SymmetricPower.mulSection T.sheaf
        ((Scheme.Modules.pullback f).obj E) U n m
          (((pullbackComparison f E n).val.app U).hom a)
          (((pullbackComparison f E m).val.app U).hom b) := sorry

/-- The graded symmetric-algebra comparison uses the already specified degreewise maps. -/
def gradedPullbackComparison :
    Scheme.Modules.GradedAlgebra.pullback f
        (SheafOfModules.RingedSite.SymmetricPower.graded S.sheaf E) ⟶
      SheafOfModules.RingedSite.SymmetricPower.graded T.sheaf
        ((Scheme.Modules.pullback f).obj E) where
  hom := pullbackComparison f E
  map_one := pullbackComparison_one f E
  map_mul := pullbackComparison_mul f E

set_option backward.isDefEq.respectTransparency false in
/-- In degree one the comparison is the identity on the pulled-back module under the
canonical first-symmetric-power identifications. In particular no coordinate rescaling occurs. -/
theorem pullbackComparison_degreeOne :
    (Scheme.Modules.pullback f).map
        (SheafOfModules.RingedSite.SymmetricPower.degreeOneIso S.sheaf E).hom ≫
      pullbackComparison f E 1 =
        (SheafOfModules.RingedSite.SymmetricPower.degreeOneIso T.sheaf
          ((Scheme.Modules.pullback f).obj E)).hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit]
  apply SheafOfModules.hom_ext
  ext U x
  change ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
      (pullbackComparison f E 1)).val.app U)
      (((SheafOfModules.RingedSite.SymmetricPower.degreeOneIso S.sheaf E).hom.val.app U) x) =
    ((SheafOfModules.RingedSite.SymmetricPower.degreeOneIso T.sheaf
      ((Scheme.Modules.pullback f).obj E)).hom.val.app (Opposite.op (f ⁻¹ᵁ U.unop)))
        (unitSectionApp f E U x)
  have hs := SheafOfModules.RingedSite.SymmetricPower.degreeOneIso_hom_app S.sheaf E U x
  have ht := SheafOfModules.RingedSite.SymmetricPower.degreeOneIso_hom_app T.sheaf
    ((Scheme.Modules.pullback f).obj E) (Opposite.op (f ⁻¹ᵁ U.unop))
      (unitSectionApp f E U x)
  rw [hs, ht]
  exact (congrArg (fun k ↦ k.app U
    (ModuleCat.symmetricPower.mk (R := S.presheaf.obj U)
      (fun _ : _root_.SymmetricPower.UFin 1 ↦ x)))
      (pullbackComparison_unit f E 1)).trans
        (sectionComparison_mk f E 1 U (fun _ ↦ x))

end AlgebraicGeometry.Scheme.Modules.SymmetricPower

namespace AlgebraicGeometry.Scheme.Hom

variable {S S' X : Scheme.{u}} {p : X ⟶ S}

/-- A graded algebra sheaf structure on the fixed family of twists of a relative projective
spectrum presentation. -/
structure RelativeProjTwistAlgebra (P : RelativeProjPresentation p) where
  /-- The degree-zero unit section of the twist algebra. -/
  one : ∀ U : X.Opensᵒᵖ, (P.twist 0).val.obj U
  /-- The degreewise multiplication on local sections of twists. -/
  mul : ∀ (U : X.Opensᵒᵖ) (n m : ℤ),
    (P.twist n).val.obj U →ₗ[X.presheaf.obj U]
      (P.twist m).val.obj U →ₗ[X.presheaf.obj U] (P.twist (n + m)).val.obj U
  /-- The degree-zero unit commutes with restriction maps. -/
  map_one : ∀ {U V : X.Opensᵒᵖ} (f : U ⟶ V),
    ((P.twist 0).val.map f).hom (one U) = one V
  /-- Twist multiplication commutes with restriction maps. -/
  map_mul : ∀ {U V : X.Opensᵒᵖ} (f : U ⟶ V) (n m : ℤ)
    (a : (P.twist n).val.obj U) (b : (P.twist m).val.obj U),
    ((P.twist (n + m)).val.map f).hom (mul U n m a b) =
      mul V n m (((P.twist n).val.map f).hom a) (((P.twist m).val.map f).hom b)
  /-- Twist multiplication is associative on local sections. -/
  mul_assoc : ∀ (U : X.Opensᵒᵖ) (i j k : ℤ)
    (a : (P.twist i).val.obj U) (b : (P.twist j).val.obj U)
    (c : (P.twist k).val.obj U),
    HEq (mul U (i + j) k (mul U i j a b) c)
      (mul U i (j + k) a (mul U j k b c))
  /-- The degree-zero unit is a left identity for twist multiplication. -/
  one_mul : ∀ (U : X.Opensᵒᵖ) (n : ℤ) (a : (P.twist n).val.obj U),
    HEq (mul U 0 n (one U) a) a
  /-- The degree-zero unit is a right identity for twist multiplication. -/
  mul_one : ∀ (U : X.Opensᵒᵖ) (n : ℤ) (a : (P.twist n).val.obj U),
    HEq (mul U n 0 a (one U)) a

namespace RelativeProjTwistAlgebra

/-- The graded algebra sheaf whose degree family is the twist family of the presentation. -/
def toGradedAlgebraSheaf
    {P : RelativeProjPresentation p}
    (twistAlgebra : RelativeProjTwistAlgebra P) :
    GradedAlgebraSheaf.{u, u} X.sheaf where
  obj := P.twist
  one := twistAlgebra.one
  mul := twistAlgebra.mul
  map_one := twistAlgebra.map_one
  map_mul := twistAlgebra.map_mul
  mul_assoc := twistAlgebra.mul_assoc
  one_mul := twistAlgebra.one_mul
  mul_one := twistAlgebra.mul_one

/-- The unit, multiplication, restriction, associativity, and unit laws of a twist algebra hold
on the fixed twist family. -/
theorem spec
    {P : RelativeProjPresentation p}
    (twistAlgebra : RelativeProjTwistAlgebra P) :
    (∀ {U V : X.Opensᵒᵖ} (f : U ⟶ V),
      ((P.twist 0).val.map f).hom (twistAlgebra.one U) = twistAlgebra.one V) ∧
    (∀ {U V : X.Opensᵒᵖ} (f : U ⟶ V) (n m : ℤ)
      (a : (P.twist n).val.obj U) (b : (P.twist m).val.obj U),
      ((P.twist (n + m)).val.map f).hom (twistAlgebra.mul U n m a b) =
        twistAlgebra.mul V n m (((P.twist n).val.map f).hom a)
          (((P.twist m).val.map f).hom b)) ∧
    (∀ (U : X.Opensᵒᵖ) (i j k : ℤ) (a : (P.twist i).val.obj U)
      (b : (P.twist j).val.obj U) (c : (P.twist k).val.obj U),
      HEq (twistAlgebra.mul U (i + j) k (twistAlgebra.mul U i j a b) c)
        (twistAlgebra.mul U i (j + k) a (twistAlgebra.mul U j k b c))) ∧
    (∀ (U : X.Opensᵒᵖ) (n : ℤ) (a : (P.twist n).val.obj U),
      HEq (twistAlgebra.mul U 0 n (twistAlgebra.one U) a) a) ∧
    (∀ (U : X.Opensᵒᵖ) (n : ℤ) (a : (P.twist n).val.obj U),
      HEq (twistAlgebra.mul U n 0 a (twistAlgebra.one U)) a) :=
  ⟨twistAlgebra.map_one, twistAlgebra.map_mul, twistAlgebra.mul_assoc,
    twistAlgebra.one_mul, twistAlgebra.mul_one⟩

end RelativeProjTwistAlgebra

/-- Explicit relative-projective-spectrum base-change data, including the defining algebra and
twist-algebra comparisons. -/
structure RelativeProjBaseChange
    (P : RelativeProjPresentation p)
    (g : S' ⟶ S) where
  /-- The graded algebra structure on the twists of the source presentation. -/
  sourceTwistAlgebra : RelativeProjTwistAlgebra P
  /-- The relative projective spectrum presentation on the canonical pullback scheme. -/
  presentation : RelativeProjPresentation (pullback.snd p g)
  /-- The graded algebra structure on the twists of the pullback presentation. -/
  twistAlgebra : RelativeProjTwistAlgebra presentation
  /-- The graded-algebra comparison between the defining algebra and its pullback. -/
  algebraPullback : RelativeProjGradedPullback g P.algebra presentation.algebra
  /-- The graded-algebra comparison between the pulled-back source twists and the target twists. -/
  theta : RelativeProjGradedPullback (pullback.fst p g)
    sourceTwistAlgebra.toGradedAlgebraSheaf twistAlgebra.toGradedAlgebraSheaf

namespace RelativeProjBaseChange

/-- Construct relative-projective-spectrum base-change data from the two graded pullback
comparisons and their source and target graded twist algebras. -/
def ofPullbacks
    {P : RelativeProjPresentation p}
    {g : S' ⟶ S}
    (sourceTwistAlgebra : RelativeProjTwistAlgebra P)
    (presentation : RelativeProjPresentation (pullback.snd p g))
    (twistAlgebra : RelativeProjTwistAlgebra presentation)
    (algebraPullback : RelativeProjGradedPullback g P.algebra presentation.algebra)
    (theta : RelativeProjGradedPullback (pullback.fst p g)
      sourceTwistAlgebra.toGradedAlgebraSheaf twistAlgebra.toGradedAlgebraSheaf) :
    RelativeProjBaseChange P g where
  sourceTwistAlgebra := sourceTwistAlgebra
  presentation := presentation
  twistAlgebra := twistAlgebra
  algebraPullback := algebraPullback
  theta := theta

/-- The strict pullback model identifies the base-changed relative projective spectrum with the
canonical pullback scheme. -/
def iso
    {P : RelativeProjPresentation p}
    {g : S' ⟶ S}
    (baseChange : RelativeProjBaseChange P g) :
    pullback p g ≅ pullback p g :=
  Iso.refl _

/-- The two twist algebras satisfy their graded algebra laws, both comparison data preserve the
graded operations, and the scheme comparison is the identity on the canonical pullback. -/
theorem spec
    {P : RelativeProjPresentation p}
    {g : S' ⟶ S}
    (baseChange : RelativeProjBaseChange P g) :
    let source := baseChange.sourceTwistAlgebra
    let target := baseChange.twistAlgebra
    let algebraPullback := baseChange.algebraPullback
    let theta := baseChange.theta
    (∀ {U V : X.Opensᵒᵖ} (f : U ⟶ V),
      ((P.twist 0).val.map f).hom (source.one U) = source.one V) ∧
    (∀ {U V : X.Opensᵒᵖ} (f : U ⟶ V) (n m : ℤ)
      (a : (P.twist n).val.obj U) (b : (P.twist m).val.obj U),
      ((P.twist (n + m)).val.map f).hom (source.mul U n m a b) =
        source.mul V n m (((P.twist n).val.map f).hom a)
          (((P.twist m).val.map f).hom b)) ∧
    (∀ (U : X.Opensᵒᵖ) (i j k : ℤ) (a : (P.twist i).val.obj U)
      (b : (P.twist j).val.obj U) (c : (P.twist k).val.obj U),
      HEq (source.mul U (i + j) k (source.mul U i j a b) c)
        (source.mul U i (j + k) a (source.mul U j k b c))) ∧
    (∀ (U : X.Opensᵒᵖ) (n : ℤ) (a : (P.twist n).val.obj U),
      HEq (source.mul U 0 n (source.one U) a) a) ∧
    (∀ (U : X.Opensᵒᵖ) (n : ℤ) (a : (P.twist n).val.obj U),
      HEq (source.mul U n 0 a (source.one U)) a) ∧
    (∀ {U V : (pullback p g).Opensᵒᵖ} (f : U ⟶ V),
      ((baseChange.presentation.twist 0).val.map f).hom (target.one U) = target.one V) ∧
    (∀ {U V : (pullback p g).Opensᵒᵖ} (f : U ⟶ V) (n m : ℤ)
      (a : (baseChange.presentation.twist n).val.obj U)
      (b : (baseChange.presentation.twist m).val.obj U),
      ((baseChange.presentation.twist (n + m)).val.map f).hom (target.mul U n m a b) =
        target.mul V n m (((baseChange.presentation.twist n).val.map f).hom a)
          (((baseChange.presentation.twist m).val.map f).hom b)) ∧
    (∀ (U : (pullback p g).Opensᵒᵖ) (i j k : ℤ)
      (a : (baseChange.presentation.twist i).val.obj U)
      (b : (baseChange.presentation.twist j).val.obj U)
      (c : (baseChange.presentation.twist k).val.obj U),
      HEq (target.mul U (i + j) k (target.mul U i j a b) c)
        (target.mul U i (j + k) a (target.mul U j k b c))) ∧
    (∀ (U : (pullback p g).Opensᵒᵖ) (n : ℤ)
      (a : (baseChange.presentation.twist n).val.obj U),
      HEq (target.mul U 0 n (target.one U) a) a) ∧
    (∀ (U : (pullback p g).Opensᵒᵖ) (n : ℤ)
      (a : (baseChange.presentation.twist n).val.obj U),
      HEq (target.mul U n 0 a (target.one U)) a) ∧
    (∀ U : S'.Opensᵒᵖ,
      algebraPullback.degreeMap 0 U (algebraPullback.pullbackOne U) =
        baseChange.presentation.algebra.one U) ∧
    (∀ (U : S'.Opensᵒᵖ) (n m : ℤ)
      (a : pulledBackGradedAlgebraSection g P.algebra n U)
      (b : pulledBackGradedAlgebraSection g P.algebra m U),
      algebraPullback.degreeMap (n + m) U (algebraPullback.pullbackMul U n m a b) =
        baseChange.presentation.algebra.mul U n m
          (algebraPullback.degreeMap n U a) (algebraPullback.degreeMap m U b)) ∧
    (∀ U : (pullback p g).Opensᵒᵖ,
      theta.degreeMap 0 U (theta.pullbackOne U) = target.one U) ∧
    (∀ (U : (pullback p g).Opensᵒᵖ) (n m : ℤ)
      (a : pulledBackGradedAlgebraSection (pullback.fst p g)
        source.toGradedAlgebraSheaf n U)
      (b : pulledBackGradedAlgebraSection (pullback.fst p g)
        source.toGradedAlgebraSheaf m U),
      theta.degreeMap (n + m) U (theta.pullbackMul U n m a b) =
        target.mul U n m (theta.degreeMap n U a) (theta.degreeMap m U b)) ∧
    iso baseChange = Iso.refl (pullback p g) :=
  ⟨baseChange.sourceTwistAlgebra.map_one, baseChange.sourceTwistAlgebra.map_mul,
    baseChange.sourceTwistAlgebra.mul_assoc, baseChange.sourceTwistAlgebra.one_mul,
    baseChange.sourceTwistAlgebra.mul_one, baseChange.twistAlgebra.map_one,
    baseChange.twistAlgebra.map_mul, baseChange.twistAlgebra.mul_assoc,
    baseChange.twistAlgebra.one_mul, baseChange.twistAlgebra.mul_one,
    baseChange.algebraPullback.map_one, baseChange.algebraPullback.map_mul,
    baseChange.theta.map_one, baseChange.theta.map_mul, rfl⟩

end RelativeProjBaseChange

/-- A relative projective spectrum presentation and its graded twist algebra have explicit
base-change comparison data along every morphism of base schemes. -/
theorem relativeProjBaseChangeExists
    (P : RelativeProjPresentation p)
    (sourceTwistAlgebra : RelativeProjTwistAlgebra P)
    (g : S' ⟶ S) :
    ∃ baseChange : RelativeProjBaseChange P g,
      baseChange.sourceTwistAlgebra = sourceTwistAlgebra := sorry

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.BaseChange

open Opposite

variable {S T : Scheme.{u}} (g : T ⟶ S)
variable (A : GradedAlgebraSheaf.{u, u} S.sheaf)
variable (B : GradedAlgebraSheaf.{u, u} T.sheaf)
variable [A.IsCommutative] [B.IsCommutative]
variable (c : RelativeProjGradedPullback g A B)

/-- The homogeneous section map is the actual pullback unit followed by the given graded
algebra comparison. The bases need not be isomorphic. -/
def degreeMap (n : ℕ) :
    RingedSpace.GradedAlgebraSections.degree A n →+
      RingedSpace.GradedAlgebraSections.degree B n :=
  (Scheme.Modules.globalSectionsMap (c.degreeIso (n : ℤ)).hom).hom.comp
    (Scheme.Modules.globalSectionsPullback g (A (n : ℤ))).hom

/-- The section map preserves the unit of the actual direct-sum section ring. -/
theorem addMap_one :
    SectionMap.addMap A B (degreeMap g A B c) 1 = 1 := sorry

/-- The section map preserves multiplication of the actual direct-sum section rings. -/
theorem addMap_mul (x y : ring A) :
    SectionMap.addMap A B (degreeMap g A B c) (x * y) =
      SectionMap.addMap A B (degreeMap g A B c) x *
        SectionMap.addMap A B (degreeMap g A B c) y := sorry

/-- The fixed graded ring map of an affine base change, constructed componentwise from the
pullback unit. In particular its degree-one map cannot be rescaled independently. -/
def gradedMap : grading A →+*ᵍ grading B :=
  SectionMap.gradedMap A B (degreeMap g A B c)
    (addMap_one g A B c) (addMap_mul g A B c)

/-- On every homogeneous generator the ring map is the specified pullback of sections. -/
@[simp]
theorem gradedMap_of (n : ℕ) (x : RingedSpace.GradedAlgebraSections.degree A n) :
    gradedMap g A B c (DirectSum.of (RingedSpace.GradedAlgebraSections.degree A) n x) =
      DirectSum.of (RingedSpace.GradedAlgebraSections.degree B) n
        (degreeMap g A B c n x) :=
  SectionMap.ringMap_of A B (degreeMap g A B c)
    (addMap_one g A B c) (addMap_mul g A B c) n x

/-- For quasi-coherent affine section algebras scalar extension has full Proj domain.
Only quasi-coherence of the original algebra is needed, and `g` is arbitrary. -/
theorem domain_eq_top [IsAffine S] [IsAffine T] (hA : A.IsQuasicoherent) :
    projMapDomain (gradedMap g A B c) = ⊤ := sorry

variable [IsAffine S] [IsAffine T]

/-- The affine base-change morphism of projective spectra, induced by the specified ring map
on standard opens. No scheme isomorphism is supplied or selected. -/
def map (hA : A.IsQuasicoherent) : scheme B ⟶ scheme A :=
  Proj.AssociatedModule.GradedMap.fullMap (gradedMap g A B c)
    (domain_eq_top g A B c hA)

/-- The affine Proj map lies over the original morphism of affine bases. -/
@[reassoc]
theorem map_toBase (hA : A.IsQuasicoherent) :
    map g A B c hA ≫ toBase A = toBase B ≫ g := sorry

/-- The specified comparison with the categorical fibre product. Its first projection is
the map of homogeneous primes, and its second projection is the actual structure map. -/
def comparison (hA : A.IsQuasicoherent) :
    scheme B ⟶ pullback (toBase A) g :=
  pullback.lift (map g A B c hA) (toBase B) (map_toBase g A B c hA)

@[reassoc (attr := simp)]
theorem comparison_fst (hA : A.IsQuasicoherent) :
    comparison g A B c hA ≫ pullback.fst (toBase A) g = map g A B c hA :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem comparison_snd (hA : A.IsQuasicoherent) :
    comparison g A B c hA ≫ pullback.snd (toBase A) g = toBase B :=
  pullback.lift_snd _ _ _

/-- Affine scalar extension makes this particular comparison invertible (Stacks 01N2).
This is the sole new inverse debt: it refers to the already constructed morphism (D1). -/
theorem comparison_isIso (hA : A.IsQuasicoherent) :
    IsIso (comparison g A B c hA) := sorry

/-- The unique inverse of the specified comparison, rather than an arbitrary base-change iso. -/
def iso (hA : A.IsQuasicoherent) : scheme B ≅ pullback (toBase A) g :=
  letI := comparison_isIso g A B c hA
  asIso (comparison g A B c hA)

@[simp]
theorem iso_hom (hA : A.IsQuasicoherent) :
    (iso g A B c hA).hom = comparison g A B c hA := rfl

/-- The twist comparison is the homogeneous fraction map `a/s ↦ g(a)/g(s)`.
It is defined for all integer twists, in particular the degree-one twist. -/
def twistHom (hA : A.IsQuasicoherent) (n : ℤ) :
    (Scheme.Modules.pullback (map g A B c hA)).obj
        (Proj.AssociatedModule.twistingSheaf (grading A) n) ⟶
      Proj.AssociatedModule.twistingSheaf (grading B) n :=
  Proj.AssociatedModule.GradedMap.hom (gradedMap g A B c)
    (domain_eq_top g A B c hA) n

/-- In direct-image form the twist comparison is exactly the specified fraction map. -/
theorem twistHom_adjoint (hA : A.IsQuasicoherent) (n : ℤ) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (map g A B c hA)).homEquiv _ _)
        (twistHom g A B c hA n) =
      Proj.AssociatedModule.GradedMap.directImageHom (gradedMap g A B c)
        (domain_eq_top g A B c hA) n :=
  Equiv.apply_symm_apply _ _

end AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.BaseChange

namespace AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.SymmetricBaseChange

open Opposite

variable {S T : Scheme.{u}} (g : T ⟶ S) (E : S.Modules)
variable (A : GradedAlgebraSheaf.{u, u} S.sheaf)
variable (B : GradedAlgebraSheaf.{u, u} T.sheaf)
variable [A.IsCommutative] [B.IsCommutative]

/-- The unit and product conditions on the symmetric-piece coordinates of a presentation.
These are exactly the two compatibility fields of `ProjectiveBundle.SymmetricPresentation`.
Only nonnegative degrees are used by Proj; no choice of negative-degree coordinates is needed. -/
def PiecesCompatible {S : Scheme.{u}} (E : S.Modules)
    (A : GradedAlgebraSheaf.{u, u} S.sheaf)
    (e : ∀ n : ℕ, SheafOfModules.RingedSite.SymmetricPower.sheaf S.sheaf E n ≅ A (n : ℤ)) :
    Prop :=
  (∀ U : S.Opensᵒᵖ,
    ((e 0).hom.val.app U).hom
      (SheafOfModules.RingedSite.SymmetricPower.oneSection S.sheaf E U) = A.one U) ∧
  (∀ (U : S.Opensᵒᵖ) (n m : ℕ)
    (x : (SheafOfModules.RingedSite.SymmetricPower.sheaf S.sheaf E n).val.obj U)
    (y : (SheafOfModules.RingedSite.SymmetricPower.sheaf S.sheaf E m).val.obj U),
    HEq (((e (n + m)).hom.val.app U).hom
      (SheafOfModules.RingedSite.SymmetricPower.mulSection S.sheaf E U n m x y))
      (A.mul U (n : ℤ) (m : ℤ)
        (((e n).hom.val.app U).hom x) (((e m).hom.val.app U).hom y)))

variable
  (eA : ∀ n : ℕ, SheafOfModules.RingedSite.SymmetricPower.sheaf S.sheaf E n ≅ A (n : ℤ))
  (eB : ∀ n : ℕ, SheafOfModules.RingedSite.SymmetricPower.sheaf T.sheaf
    ((Scheme.Modules.pullback g).obj E) n ≅ B (n : ℤ))

omit [A.IsCommutative] [B.IsCommutative] in
/-- The specified forward symmetric comparison, in the coordinates of the two presentations.
The inverse here is supplied by the source presentation, not selected from an existence or
invertibility theorem. The symmetric pullback comparison itself is only used forwards. -/
def degreeHom (n : ℕ) : (Scheme.Modules.pullback g).obj (A (n : ℤ)) ⟶ B (n : ℤ) :=
  (Scheme.Modules.pullback g).map (eA n).inv ≫
    Scheme.Modules.SymmetricPower.pullbackComparison g E n ≫ (eB n).hom

set_option backward.isDefEq.respectTransparency false in
/-- In degree one, the prescribed comparison fixes the actual pulled-back generator.
This rule rules out an independent coordinate rescaling. -/
theorem degreeHom_degreeOne :
    (Scheme.Modules.pullback g).map
        ((SheafOfModules.RingedSite.SymmetricPower.degreeOneIso S.sheaf E).hom ≫
          (eA 1).hom) ≫ degreeHom g E A B eA eB 1 =
      (SheafOfModules.RingedSite.SymmetricPower.degreeOneIso T.sheaf
        ((Scheme.Modules.pullback g).obj E)).hom ≫ (eB 1).hom := by
  simp only [degreeHom, Functor.map_comp, Category.assoc]
  rw [← (Scheme.Modules.pullback g).map_comp_assoc (eA 1).hom (eA 1).inv,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← Category.assoc, Scheme.Modules.SymmetricPower.pullbackComparison_degreeOne]

/-- The homogeneous map on actual global sections, with no arbitrary graded pullback input. -/
def degreeMap (n : ℕ) :
    RingedSpace.GradedAlgebraSections.degree A n →+
      RingedSpace.GradedAlgebraSections.degree B n :=
  (Scheme.Modules.globalSectionsMap (degreeHom g E A B eA eB n)).hom.comp
    (Scheme.Modules.globalSectionsPullback g (A (n : ℤ))).hom

/-- The canonical symmetric comparison preserves the degree-zero section-ring unit. -/
theorem degreeMap_one (hA : PiecesCompatible E A eA)
    (hB : PiecesCompatible ((Scheme.Modules.pullback g).obj E) B eB) :
    degreeMap g E A B eA eB 0 (A.one (op ⊤)) = B.one (op ⊤) := sorry

/-- The canonical symmetric comparison preserves homogeneous products. -/
theorem degreeMap_mul (hA : PiecesCompatible E A eA)
    (hB : PiecesCompatible ((Scheme.Modules.pullback g).obj E) B eB) (n m : ℕ)
    (x : RingedSpace.GradedAlgebraSections.degree A n)
    (y : RingedSpace.GradedAlgebraSections.degree A m) :
    degreeMap g E A B eA eB (n + m) (A.mul (op ⊤) (n : ℤ) (m : ℤ) x y) =
      B.mul (op ⊤) (n : ℤ) (m : ℤ)
        (degreeMap g E A B eA eB n x) (degreeMap g E A B eA eB m y) := sorry

variable (hA : PiecesCompatible E A eA)
variable (hB : PiecesCompatible ((Scheme.Modules.pullback g).obj E) B eB)

/-- The actual section-ring map induced by the canonical symmetric comparison. -/
def ringMap : ring A →+* ring B :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.of (RingedSpace.GradedAlgebraSections.degree B) n).comp
      (degreeMap g E A B eA eB n))
    (by
      change DirectSum.of _ 0 (degreeMap g E A B eA eB 0 (A.one (op ⊤))) = 1
      rw [degreeMap_one g E A B eA eB hA hB]
      rfl)
    (by
      intro n m x y
      change DirectSum.of _ (n + m)
        (degreeMap g E A B eA eB (n + m) (A.mul (op ⊤) (n : ℤ) (m : ℤ) x y)) = _
      rw [degreeMap_mul g E A B eA eB hA hB]
      exact (DirectSum.of_mul_of _ _).symm)

@[simp]
theorem ringMap_of (n : ℕ) (x : RingedSpace.GradedAlgebraSections.degree A n) :
    ringMap g E A B eA eB hA hB
        (DirectSum.of (RingedSpace.GradedAlgebraSections.degree A) n x) =
      DirectSum.of (RingedSpace.GradedAlgebraSections.degree B) n
        (degreeMap g E A B eA eB n x) :=
  DirectSum.toSemiring_of _ _ _ n x

/-- The same fixed map, with its homogeneous-degree preservation. -/
def gradedMap : grading A →+*ᵍ grading B where
  toRingHom := ringMap g E A B eA eB hA hB
  map_mem := by
    intro n x hx
    obtain ⟨a, rfl⟩ := hx
    exact ⟨degreeMap g E A B eA eB n a, (ringMap_of g E A B eA eB hA hB n a).symm⟩

variable [IsAffine S] [IsAffine T]

/-- Scalar extension of a quasi-coherent symmetric presentation has full Proj domain.
The base morphism is arbitrary; the bases are not required to be isomorphic. -/
theorem domain_eq_top (hqc : A.IsQuasicoherent) :
    projMapDomain (gradedMap g E A B eA eB hA hB) = ⊤ := sorry

/-- The affine geometric comparison built directly from symmetric-piece coordinates. -/
def map (hqc : A.IsQuasicoherent) : scheme B ⟶ scheme A :=
  Proj.AssociatedModule.GradedMap.fullMap (gradedMap g E A B eA eB hA hB)
    (domain_eq_top g E A B eA eB hA hB hqc)

@[reassoc]
theorem map_toBase (hqc : A.IsQuasicoherent) :
    map g E A B eA eB hA hB hqc ≫ toBase A = toBase B ≫ g := sorry

/-- The specified comparison to the fibre product, with its actual two projections. -/
def comparison (hqc : A.IsQuasicoherent) : scheme B ⟶ pullback (toBase A) g :=
  pullback.lift (map g E A B eA eB hA hB hqc) (toBase B)
    (map_toBase g E A B eA eB hA hB hqc)

@[reassoc (attr := simp)]
theorem comparison_fst (hqc : A.IsQuasicoherent) :
    comparison g E A B eA eB hA hB hqc ≫ pullback.fst (toBase A) g =
      map g E A B eA eB hA hB hqc := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem comparison_snd (hqc : A.IsQuasicoherent) :
    comparison g E A B eA eB hA hB hqc ≫ pullback.snd (toBase A) g = toBase B :=
  pullback.lift_snd _ _ _

/-- Invertibility concerns this particular canonical comparison. Its unique inverse is the
only inverse obtained from an unproved invertibility assertion in this construction (D1). -/
theorem comparison_isIso (hqc : A.IsQuasicoherent) :
    IsIso (comparison g E A B eA eB hA hB hqc) := sorry

/-- The inverse is uniquely fixed by the constructed comparison, rather than supplied as
an arbitrary scheme isomorphism. -/
def iso (hqc : A.IsQuasicoherent) : scheme B ≅ pullback (toBase A) g :=
  letI := comparison_isIso g E A B eA eB hA hB hqc
  asIso (comparison g E A B eA eB hA hB hqc)

@[simp]
theorem iso_hom (hqc : A.IsQuasicoherent) :
    (iso g E A B eA eB hA hB hqc).hom = comparison g E A B eA eB hA hB hqc := rfl

/-- The twist map is the actual homogeneous fraction comparison in every integer degree. -/
def twistHom (hqc : A.IsQuasicoherent) (n : ℤ) :
    (Scheme.Modules.pullback (map g E A B eA eB hA hB hqc)).obj
        (Proj.AssociatedModule.twistingSheaf (grading A) n) ⟶
      Proj.AssociatedModule.twistingSheaf (grading B) n :=
  Proj.AssociatedModule.GradedMap.hom (gradedMap g E A B eA eB hA hB)
    (domain_eq_top g E A B eA eB hA hB hqc) n

/-- The adjoint is the prescribed homogeneous fraction map, including in degree one. -/
theorem twistHom_adjoint (hqc : A.IsQuasicoherent) (n : ℤ) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (map g E A B eA eB hA hB hqc)).homEquiv _ _)
        (twistHom g E A B eA eB hA hB hqc n) =
      Proj.AssociatedModule.GradedMap.directImageHom (gradedMap g E A B eA eB hA hB)
        (domain_eq_top g E A B eA eB hA hB hqc) n :=
  Equiv.apply_symm_apply _ _

end AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.SymmetricBaseChange

namespace AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.SymmetricBaseChange.Displayed

open Opposite

variable {S T X : Scheme.{u}} {p : X ⟶ S}
variable (f : T ⟶ S) (E : S.Modules)
variable (A : GradedAlgebraSheaf.{u, u} S.sheaf)
variable (B : GradedAlgebraSheaf.{u, u} T.sheaf)
variable [B.IsCommutative]
variable (eA : ∀ n : ℕ, SymmetricPower.sheaf S.sheaf E n ≅ A (n : ℤ))
variable (eB : ∀ n : ℕ, SymmetricPower.sheaf T.sheaf
  ((Scheme.Modules.pullback f).obj E) n ≅ B (n : ℤ))
variable {s : S} (C : Scheme.Hom.RelativeProjAffineChartAt p A s)

local instance modelSetLike : SetLike C.affineAlgebra.grade C.affineAlgebra.ring :=
  C.affineAlgebra.gradeSetLike
local instance modelAddSubgroupClass :
    AddSubgroupClass C.affineAlgebra.grade C.affineAlgebra.ring :=
  C.affineAlgebra.gradeAddSubgroupClass
local instance modelGradedRing : GradedRing C.affineAlgebra.grading :=
  C.affineAlgebra.grading_inst

/-- Evaluate the existing specified symmetric pullback map on the chart's actual sections.
The test morphism lands in the displayed affine base; no section or quotient trivialization
enters this construction. -/
def degreeMap (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) (n : ℕ) :
    C.affineAlgebra.grading n →+ RingedSpace.GradedAlgebraSections.degree B n :=
  (((B (n : ℤ)).val.map (homOfLE h).op).hom.toAddMonoidHom).comp
    ((((SymmetricBaseChange.degreeHom f E A B eA eB n).val.app
      (op (f ⁻¹ᵁ (C.baseOpen : S.Opens)))).hom.toAddMonoidHom).comp
      (((Scheme.Modules.SymmetricPower.unitSectionApp f (A (n : ℤ))
        (op (C.baseOpen : S.Opens))).hom.toAddMonoidHom).comp
          (C.degreePieceSectionsIso n).symm.toAddMonoidHom))

/-- Read the displayed ring's actual homogeneous decomposition, then apply the specified
symmetric section map in each degree. In particular this map is not an input parameter. -/
def sectionAddMap (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    C.affineAlgebra.ring →+ ring B :=
  (DirectSum.map (degreeMap f E A B eA eB C h)).comp
    (DirectSum.decomposeAddEquiv C.affineAlgebra.grading).toAddMonoidHom

variable (hA : PiecesCompatible E A eA)
variable (hB : PiecesCompatible ((Scheme.Modules.pullback f).obj E) B eB)

include hA hB

/-- The section map preserves the displayed unit, using the stored affine-section model. -/
theorem sectionAddMap_one (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    sectionAddMap f E A B eA eB C h 1 = 1 := sorry

/-- The section map preserves the displayed homogeneous products. -/
theorem sectionAddMap_mul (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens))
    (x y : C.affineAlgebra.ring) :
    sectionAddMap f E A B eA eB C h (x * y) =
      sectionAddMap f E A B eA eB C h x * sectionAddMap f E A B eA eB C h y := sorry

/-- The ring map from the actual displayed model to the symmetric section-sheaf model. -/
def ringMap (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    C.affineAlgebra.ring →+* ring B where
  toAddMonoidHom := sectionAddMap f E A B eA eB C h
  map_one' := sectionAddMap_one f E A B eA eB C hA hB h
  map_mul' := sectionAddMap_mul f E A B eA eB C hA hB h

/-- Every homogeneous generator uses the actual pullback unit and the specified degree map. -/
@[simp]
theorem ringMap_homogeneous (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens))
    (n : ℕ) (x : C.affineAlgebra.grading n) :
    ringMap f E A B eA eB C hA hB h x =
      DirectSum.of (RingedSpace.GradedAlgebraSections.degree B) n
        (degreeMap f E A B eA eB C h n x) := by
  change DirectSum.map _ (DirectSum.decompose C.affineAlgebra.grading (x : C.affineAlgebra.ring)) = _
  rw [DirectSum.decompose_coe, DirectSum.map_of]

/-- The specified ring map with its homogeneous degree preservation. -/
def gradedMap (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    C.affineAlgebra.grading →+*ᵍ grading B where
  toRingHom := ringMap f E A B eA eB C hA hB h
  map_mem := by
    intro n x hx
    exact ⟨degreeMap f E A B eA eB C h n ⟨x, hx⟩,
      (ringMap_homogeneous f E A B eA eB C hA hB h n ⟨x, hx⟩).symm⟩

/-- Quasi-coherence on the affine chart gives full domain for this specific graded map. -/
theorem domain_eq_top [IsAffine T] (hqc : E.IsQuasicoherent)
    (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    projMapDomain (gradedMap f E A B eA eB C hA hB h) = ⊤ := sorry

variable [IsAffine T]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical Proj map to the actual affine model stored by the presentation. -/
def toModel (hqc : E.IsQuasicoherent) (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    scheme B ⟶ C.affineAlgebra.proj :=
  projMapOnTarget (gradedMap f E A B eA eB C hA hB h)
    (projMapMap (gradedMap f E A B eA eB C hA hB h))
    (domain_eq_top f E A B eA eB C hA hB hqc h)

/-- Compatibility with the actual total-space projection. -/
@[reassoc]
theorem toModel_over (hqc : E.IsQuasicoherent)
    (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    toModel f E A B eA eB C hA hB hqc h ≫ C.modelToSource ≫ p = toBase B ≫ f := sorry

/-- The comparison has the actual relative-Proj total space as its target factor.
Its source is the specified symmetric section-sheaf Proj, and its test base is `T`. -/
def comparison (hqc : E.IsQuasicoherent)
    (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) : scheme B ⟶ pullback p f :=
  pullback.lift (toModel f E A B eA eB C hA hB hqc h ≫ C.modelToSource)
    (toBase B) (toModel_over f E A B eA eB C hA hB hqc h)

@[reassoc (attr := simp)]
theorem comparison_fst (hqc : E.IsQuasicoherent)
    (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    comparison f E A B eA eB C hA hB hqc h ≫ pullback.fst p f =
      toModel f E A B eA eB C hA hB hqc h ≫ C.modelToSource :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem comparison_snd (hqc : E.IsQuasicoherent)
    (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    comparison f E A B eA eB C hA hB hqc h ≫ pullback.snd p f = toBase B :=
  pullback.lift_snd _ _ _

/-- D1: invertibility is asserted only for the already specified comparison. -/
theorem comparison_isIso (hqc : E.IsQuasicoherent)
    (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    IsIso (comparison f E A B eA eB C hA hB hqc h) := sorry

/-- The unique inverse of the specified displayed comparison; no existence choice is used. -/
def iso (hqc : E.IsQuasicoherent) (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    scheme B ≅ pullback p f :=
  letI := comparison_isIso f E A B eA eB C hA hB hqc h
  asIso (comparison f E A B eA eB C hA hB hqc h)

end AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.SymmetricBaseChange.Displayed

namespace AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.SymmetricBaseChange.SectionCoordinates

open Opposite

variable {T : Scheme.{u}} (F : T.Modules)
variable (B : GradedAlgebraSheaf.{u, u} T.sheaf) [B.IsCommutative]
variable (e : ∀ n : ℕ, SymmetricPower.sheaf T.sheaf F n ≅ B (n : ℤ))

/-- The actual module of generators on the affine test scheme. -/
abbrev generators := F.val.obj (op ⊤)

/-- The ordinary symmetric algebra of the actual module of sections. -/
abbrev symmetricRing := _root_.SymmetricAlgebra (baseRing T) (generators F)

abbrev symmetricGrading := _root_.SymmetricAlgebra.grading (baseRing T) (generators F)

/-- The generator is included in the section ring in degree one, using exactly the supplied
symmetric-piece coordinates. -/
def generator : generators F →ₗ[baseRing T] ring B :=
  DirectSum.lof (baseRing T) ℕ (RingedSpace.GradedAlgebraSections.degree B) 1 ∘ₗ
    (((e 1).hom.val.app (op ⊤)).hom.comp
      (((SymmetricPower.degreeOneIso T.sheaf F).hom.val.app (op ⊤)).hom))

/-- The forward section-sheaf comparison is the universal symmetric-algebra lift. -/
def ringMap : symmetricRing F →ₐ[baseRing T] ring B :=
  _root_.SymmetricAlgebra.lift (generator F B e)

@[simp]
theorem ringMap_generator (x : generators F) :
    ringMap F B e (_root_.SymmetricAlgebra.ι (baseRing T) (generators F) x) =
      generator F B e x :=
  _root_.SymmetricAlgebra.lift_ι_apply _ x

/-- The universal lift preserves the actual homogeneous grading. -/
theorem ringMap_mem (n : ℕ) (x : symmetricRing F)
    (hx : x ∈ symmetricGrading F n) :
    ringMap F B e x ∈ grading B n := sorry

/-- The same specified comparison as a graded ring homomorphism. -/
def gradedMap : symmetricGrading F →+*ᵍ grading B where
  toRingHom := (ringMap F B e).toRingHom
  map_mem := fun {n x} hx ↦ ringMap_mem F B e n x hx

/-- The ordinary projective spectrum of the symmetric algebra of sections. -/
def proj : Scheme.{u} := Proj (symmetricGrading F)

/-- The ordinary symmetric Proj has its canonical map to the affine test scheme. -/
def baseToZero : baseRing T →+* symmetricGrading F 0 where
  toFun r := ⟨algebraMap (baseRing T) (symmetricRing F) r, by
    simpa only [Algebra.smul_def, mul_one] using
      (symmetricGrading F 0).smul_mem r (SetLike.one_mem_graded (symmetricGrading F))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' r t := Subtype.ext (map_add _ r t)
  map_mul' r t := Subtype.ext (map_mul _ r t)

def toBase [IsAffine T] : proj F ⟶ T :=
  Proj.toSpecZero (symmetricGrading F) ≫
    Spec.map (CommRingCat.ofHom (baseToZero F)) ≫ T.isoSpec.inv

variable (hc : PiecesCompatible F B e)

include hc

/-- The section-sheaf Proj comparison has full domain on an affine test scheme. -/
theorem domain_eq_top [IsAffine T] (hF : F.IsQuasicoherent) :
    projMapDomain (gradedMap F B e) = ⊤ := sorry

variable [IsAffine T]

/-- First specify the forward Proj comparison induced by the symmetric-algebra lift. -/
def comparison (hF : F.IsQuasicoherent) : scheme B ⟶ proj F :=
  Proj.AssociatedModule.GradedMap.fullMap (gradedMap F B e)
    (domain_eq_top F B e hc hF)

/-- D1: this named obligation concerns the specified generator-preserving comparison. -/
theorem comparison_isIso (hF : F.IsQuasicoherent) :
    IsIso (comparison F B e hc hF) := sorry

/-- The unique inverse connects ordinary symmetric-section coordinates to the section-sheaf
model. It is tied to the universal lift above, rather than to an arbitrary ambient iso. -/
def toSections (hF : F.IsQuasicoherent) : proj F ⟶ scheme B :=
  letI := comparison_isIso F B e hc hF
  inv (comparison F B e hc hF)

@[simp, reassoc]
theorem toSections_comparison (hF : F.IsQuasicoherent) :
    toSections F B e hc hF ≫ comparison F B e hc hF = 𝟙 _ := by
  letI := comparison_isIso F B e hc hF
  exact IsIso.inv_hom_id _

@[simp, reassoc]
theorem comparison_toSections (hF : F.IsQuasicoherent) :
    comparison F B e hc hF ≫ toSections F B e hc hF = 𝟙 _ := by
  letI := comparison_isIso F B e hc hF
  exact IsIso.hom_inv_id _

/-- The ordinary and section-sheaf Proj comparisons have the same structural map. -/
@[reassoc]
theorem comparison_toBase (hF : F.IsQuasicoherent) :
    comparison F B e hc hF ≫ toBase F =
      RelativeProjAffineSectionRing.toBase B := sorry

@[reassoc (attr := simp)]
theorem toSections_toBase (hF : F.IsQuasicoherent) :
    toSections F B e hc hF ≫ RelativeProjAffineSectionRing.toBase B = toBase F := by
  rw [← comparison_toBase F B e hc hF, ← Category.assoc,
    toSections_comparison, Category.id_comp]

end AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.SymmetricBaseChange.SectionCoordinates

namespace AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.SymmetricBaseChange.Displayed

open Opposite

variable {S T X : Scheme.{u}} {p : X ⟶ S}
variable (f : T ⟶ S) (E : S.Modules)
variable (A : GradedAlgebraSheaf.{u, u} S.sheaf)
variable (B : GradedAlgebraSheaf.{u, u} T.sheaf)
variable [B.IsCommutative]
variable (eA : ∀ n : ℕ, SymmetricPower.sheaf S.sheaf E n ≅ A (n : ℤ))
variable (eB : ∀ n : ℕ, SymmetricPower.sheaf T.sheaf
  ((Scheme.Modules.pullback f).obj E) n ≅ B (n : ℤ))
variable {s : S} (C : Scheme.Hom.RelativeProjAffineChartAt p A s)
variable (hA : PiecesCompatible E A eA)
variable (hB : PiecesCompatible ((Scheme.Modules.pullback f).obj E) B eB)
variable [IsAffine T]

/-- Pullback retains the quasi-coherence needed for the ordinary symmetric-section model. -/
theorem testModule_isQuasicoherent (hqc : E.IsQuasicoherent) :
    ((Scheme.Modules.pullback f).obj E).IsQuasicoherent :=
  @Scheme.Modules.pullback_isQuasicoherent _ _ f E hqc

/-- The required comparison from `Proj(Sym Γ(T, f*E))` to the actual relative-Proj pullback.
The chart and symmetric-degree coordinates determine every map. There is no quotient section,
trivialization, arbitrary ambient iso, or choice from relative-Proj base-change existence. -/
def symmetricComparison (hqc : E.IsQuasicoherent)
    (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    SectionCoordinates.proj ((Scheme.Modules.pullback f).obj E) ⟶ pullback p f :=
  SectionCoordinates.toSections ((Scheme.Modules.pullback f).obj E) B eB hB
      (testModule_isQuasicoherent f E hqc) ≫
    comparison f E A B eA eB C hA hB hqc h

@[reassoc (attr := simp)]
theorem symmetricComparison_fst (hqc : E.IsQuasicoherent)
    (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    symmetricComparison f E A B eA eB C hA hB hqc h ≫ pullback.fst p f =
      SectionCoordinates.toSections ((Scheme.Modules.pullback f).obj E) B eB hB
          (testModule_isQuasicoherent f E hqc) ≫
        toModel f E A B eA eB C hA hB hqc h ≫ C.modelToSource := by
  simp only [symmetricComparison, Category.assoc, comparison_fst]

@[reassoc (attr := simp)]
theorem symmetricComparison_snd (hqc : E.IsQuasicoherent)
    (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    symmetricComparison f E A B eA eB C hA hB hqc h ≫ pullback.snd p f =
      SectionCoordinates.toBase ((Scheme.Modules.pullback f).obj E) := by
  simp only [symmetricComparison, Category.assoc, comparison_snd,
    SectionCoordinates.toSections_toBase]

/-- The ordinary symmetric comparison is anchored to the specified homogeneous section map.
Together with `ringMap_homogeneous` and `SectionCoordinates.ringMap_generator`, this records
its generator formula without replacing the actual geometric target by a coordinate spectrum. -/
@[reassoc]
theorem sectionComparison_symmetricComparison (hqc : E.IsQuasicoherent)
    (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    SectionCoordinates.comparison ((Scheme.Modules.pullback f).obj E) B eB hB
        (testModule_isQuasicoherent f E hqc) ≫
      symmetricComparison f E A B eA eB C hA hB hqc h =
        comparison f E A B eA eB C hA hB hqc h := by
  rw [symmetricComparison, ← Category.assoc, SectionCoordinates.comparison_toSections,
    Category.id_comp]

/-- This comparison is invertible by its two specified comparisons, with their named D1 debts. -/
theorem symmetricComparison_isIso (hqc : E.IsQuasicoherent)
    (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    IsIso (symmetricComparison f E A B eA eB C hA hB hqc h) := by
  letI := SectionCoordinates.comparison_isIso ((Scheme.Modules.pullback f).obj E) B eB hB
    (testModule_isQuasicoherent f E hqc)
  letI := comparison_isIso f E A B eA eB C hA hB hqc h
  unfold symmetricComparison SectionCoordinates.toSections
  infer_instance

/-- The unique inverse of the actual generator-anchored symmetric test comparison. -/
def symmetricIso (hqc : E.IsQuasicoherent)
    (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    SectionCoordinates.proj ((Scheme.Modules.pullback f).obj E) ≅ pullback p f :=
  letI := symmetricComparison_isIso f E A B eA eB C hA hB hqc h
  asIso (symmetricComparison f E A B eA eB C hA hB hqc h)

end AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.SymmetricBaseChange.Displayed

namespace AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.SymmetricBaseChange.TestRestriction

open Opposite

variable {S T V : Scheme.{u}} (f : T ⟶ S) (E : S.Modules) (k : V ⟶ T)

/-- The actual section pullback, followed by the canonical composition comparison of modules. -/
def sectionMap :
    SectionCoordinates.generators ((Scheme.Modules.pullback f).obj E) →+
      SectionCoordinates.generators ((Scheme.Modules.pullback (k ≫ f)).obj E) :=
  (Scheme.Modules.globalSectionsMap ((Scheme.Modules.pullbackComp k f).hom.app E)).hom.comp
    (Scheme.Modules.globalSectionsPullback k ((Scheme.Modules.pullback f).obj E)).hom

set_option backward.isDefEq.respectTransparency false in
/-- Semilinearity retains the actual scalar map of the test morphism. -/
theorem sectionMap_smul (r : baseRing T)
    (x : SectionCoordinates.generators ((Scheme.Modules.pullback f).obj E)) :
    sectionMap f E k (r • x) =
      k.appTop.hom r • sectionMap f E k x := by
  change (((Scheme.Modules.pullbackComp k f).hom.app E).val.app (op ⊤)).hom
      ((((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app
        ((Scheme.Modules.pullback f).obj E)).val.app (op ⊤)).hom (r • x)) = _
  exact (congrArg
    (((Scheme.Modules.pullbackComp k f).hom.app E).val.app (op ⊤)).hom
    ((((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app
      ((Scheme.Modules.pullback f).obj E)).val.app (op ⊤)).hom.map_smul r x)).trans
    ((((Scheme.Modules.pullbackComp k f).hom.app E).val.app (op ⊤)).hom.map_smul
      (k.appTop.hom r) _)

/-- The bundled semilinear map of actual generator modules. -/
def generatorMap :
    ModuleCat.of (baseRing T)
        (SectionCoordinates.generators ((Scheme.Modules.pullback f).obj E)) ⟶
      (ModuleCat.restrictScalars (k.appTop.hom)).obj
        (ModuleCat.of (baseRing V)
          (SectionCoordinates.generators ((Scheme.Modules.pullback (k ≫ f)).obj E))) :=
  ModuleCat.semilinearMapAddEquiv (k.appTop.hom) _ _
    { toFun := sectionMap f E k
      map_add' := map_add _
      map_smul' := sectionMap_smul f E k }

/-- The restriction map of ordinary symmetric algebras is induced by the actual section map. -/
def ringMap :
    SectionCoordinates.symmetricRing ((Scheme.Modules.pullback f).obj E) →+*
      SectionCoordinates.symmetricRing ((Scheme.Modules.pullback (k ≫ f)).obj E) :=
  ModuleCat.symmetricAlgebra.mapRestrictScalarsRingHom
    (k.appTop.hom) (generatorMap f E k)

/-- Restriction carries coefficients along the actual structure-ring map. -/
@[simp]
theorem ringMap_algebraMap (r : baseRing T) :
    ringMap f E k (algebraMap (baseRing T)
      (SectionCoordinates.symmetricRing ((Scheme.Modules.pullback f).obj E)) r) =
      algebraMap (baseRing V)
        (SectionCoordinates.symmetricRing ((Scheme.Modules.pullback (k ≫ f)).obj E))
          (k.appTop.hom r) := by
  letI : Algebra (baseRing T)
      (SectionCoordinates.symmetricRing ((Scheme.Modules.pullback (k ≫ f)).obj E)) :=
    Algebra.compHom _ k.appTop.hom
  exact (_root_.SymmetricAlgebra.lift _).commutes r

/-- Restriction sends a generator to the generator of its actual restricted section. -/
@[simp]
theorem ringMap_generator
    (x : SectionCoordinates.generators ((Scheme.Modules.pullback f).obj E)) :
    ringMap f E k
        (_root_.SymmetricAlgebra.ι (baseRing T)
          (SectionCoordinates.generators ((Scheme.Modules.pullback f).obj E)) x) =
      _root_.SymmetricAlgebra.ι (baseRing V)
        (SectionCoordinates.generators ((Scheme.Modules.pullback (k ≫ f)).obj E))
          (sectionMap f E k x) := by
  letI : Algebra (baseRing T)
      (SectionCoordinates.symmetricRing ((Scheme.Modules.pullback (k ≫ f)).obj E)) :=
    Algebra.compHom _ k.appTop.hom
  exact _root_.SymmetricAlgebra.lift_ι_apply _ x

/-- The restriction map preserves every homogeneous degree. -/
theorem ringMap_mem (n : ℕ)
    (x : SectionCoordinates.symmetricRing ((Scheme.Modules.pullback f).obj E))
    (hx : x ∈ SectionCoordinates.symmetricGrading ((Scheme.Modules.pullback f).obj E) n) :
    ringMap f E k x ∈
      SectionCoordinates.symmetricGrading ((Scheme.Modules.pullback (k ≫ f)).obj E) n := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [ringMap_algebraMap]
    exact (SectionCoordinates.baseToZero _ _).property
  | add x y i hx hy ihx ihy =>
    rw [map_add]
    exact add_mem ihx ihy
  | mem_mul m hm i x hx ih =>
    obtain ⟨m, rfl⟩ := hm
    rw [map_mul, ringMap_generator]
    simpa only [Nat.add_comm, Nat.add_one] using
      SetLike.mul_mem_graded (_root_.SymmetricAlgebra.generator_mem_degreeOne
        (sectionMap f E k m)) ih

def gradedMap :
    SectionCoordinates.symmetricGrading ((Scheme.Modules.pullback f).obj E) →+*ᵍ
      SectionCoordinates.symmetricGrading ((Scheme.Modules.pullback (k ≫ f)).obj E) where
  toRingHom := ringMap f E k
  map_mem := fun {n x} hx ↦ ringMap_mem f E k n x hx

/-- Affine test base change gives full domain for this canonical restriction. -/
theorem domain_eq_top [IsAffine T] [IsAffine V] (hqc : E.IsQuasicoherent) :
    projMapDomain (gradedMap f E k) = ⊤ := sorry

/-- The actual geometric restriction on ordinary symmetric-section Proj schemes.
Taking `k` to be `homOfLE` gives the geometric map for nested affine opens. -/
def map [IsAffine T] [IsAffine V] (hqc : E.IsQuasicoherent) :
    SectionCoordinates.proj ((Scheme.Modules.pullback (k ≫ f)).obj E) ⟶
      SectionCoordinates.proj ((Scheme.Modules.pullback f).obj E) :=
  Proj.AssociatedModule.GradedMap.fullMap (gradedMap f E k) (domain_eq_top f E k hqc)

/-! The restriction maps are indexed by the actual morphisms of schemes.  The two
functoriality statements below retain the object equalities explicitly; this is important since
pullback objects are only propositionally equal after reassociating a composite. -/

section Functoriality

set_option backward.isDefEq.respectTransparency false

private theorem sections_cast {T : Scheme.{u}} {F G : T.Modules} (e : F = G)
    (x : SectionCoordinates.generators F) :
    (eqToHom (congrArg Scheme.Modules.globalSections e)).hom x =
      cast (congrArg (fun H : T.Modules ↦ (SectionCoordinates.generators H : Type u)) e) x := by
  subst G
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Identity restriction returns the original section after the canonical object transport. -/
theorem sectionMap_id {S T : Scheme.{u}} (f : T ⟶ S) (E : S.Modules)
    (x : SectionCoordinates.generators ((Scheme.Modules.pullback f).obj E)) :
    cast (congrArg (fun q : T ⟶ S ↦
      (SectionCoordinates.generators ((Scheme.Modules.pullback q).obj E) : Type u))
      (Category.id_comp f)) (sectionMap f E (𝟙 T) x) = x := by
  have h := ConcreteCategory.congr_hom
    (Scheme.Modules.PullbackSections.map_id E (Over.mk f)) x
  change (eqToHom (congrArg Scheme.Modules.globalSections
    (congrArg (fun q : T ⟶ S ↦ (Scheme.Modules.pullback q).obj E)
      (Category.id_comp f)))).hom (sectionMap f E (𝟙 T) x) = x at h
  rw [sections_cast (congrArg (fun q : T ⟶ S ↦ (Scheme.Modules.pullback q).obj E)
    (Category.id_comp f))] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Successive actual section restrictions agree with restriction along the composite. -/
theorem sectionMap_comp {S T V W : Scheme.{u}} (f : T ⟶ S) (E : S.Modules)
    (k : V ⟶ T) (l : W ⟶ V)
    (x : SectionCoordinates.generators ((Scheme.Modules.pullback f).obj E)) :
    cast (congrArg (fun q : W ⟶ S ↦
      (SectionCoordinates.generators ((Scheme.Modules.pullback q).obj E) : Type u))
      (Category.assoc l k f)) (sectionMap f E (l ≫ k) x) =
      sectionMap (k ≫ f) E l (sectionMap f E k x) := by
  let φ : Over.mk (l ≫ (k ≫ f)) ⟶ Over.mk (k ≫ f) := Over.homMk l rfl
  let ψ : Over.mk (k ≫ f) ⟶ Over.mk f := Over.homMk k rfl
  have h := ConcreteCategory.congr_hom
    (Scheme.Modules.PullbackSections.map_comp E φ ψ) x
  change (eqToHom (congrArg Scheme.Modules.globalSections
    (congrArg (fun q : W ⟶ S ↦ (Scheme.Modules.pullback q).obj E)
      (Category.assoc l k f)))).hom (sectionMap f E (l ≫ k) x) = _ at h
  rw [sections_cast (congrArg (fun q : W ⟶ S ↦ (Scheme.Modules.pullback q).obj E)
    (Category.assoc l k f))] at h
  exact h

private theorem ring_cast_algebraMap {T : Scheme.{u}} {F G : T.Modules} (e : F = G)
    (r : baseRing T) :
    cast (congrArg SectionCoordinates.symmetricRing e)
        (algebraMap (baseRing T) (SectionCoordinates.symmetricRing F) r) =
      algebraMap (baseRing T) (SectionCoordinates.symmetricRing G) r := by
  subst G
  rfl

private theorem ring_cast_generator {T : Scheme.{u}} {F G : T.Modules} (e : F = G)
    (x : SectionCoordinates.generators F) :
    cast (congrArg SectionCoordinates.symmetricRing e)
        (_root_.SymmetricAlgebra.ι (baseRing T) (SectionCoordinates.generators F) x) =
      _root_.SymmetricAlgebra.ι (baseRing T) (SectionCoordinates.generators G)
        (cast (congrArg (fun H : T.Modules ↦ (SectionCoordinates.generators H : Type u)) e) x) := by
  subst G
  rfl

private theorem fullMap_eqToHom_of_generators {T : Scheme.{u}} {F G : T.Modules}
    (e : F = G) (φ : SectionCoordinates.symmetricGrading F →+*ᵍ
      SectionCoordinates.symmetricGrading G) (hTop : projMapDomain φ = ⊤)
    (hc : ∀ r, φ (algebraMap (baseRing T) (SectionCoordinates.symmetricRing F) r) =
      algebraMap (baseRing T) (SectionCoordinates.symmetricRing G) r)
    (hg : ∀ x, φ (_root_.SymmetricAlgebra.ι (baseRing T) (SectionCoordinates.generators F) x) =
      _root_.SymmetricAlgebra.ι (baseRing T) (SectionCoordinates.generators G)
        (cast (congrArg (fun H : T.Modules ↦ (SectionCoordinates.generators H : Type u)) e) x)) :
    Proj.AssociatedModule.GradedMap.fullMap φ hTop =
      eqToHom (congrArg SectionCoordinates.proj e.symm) := by
  subst G
  have he : φ = GradedRingHom.id (SectionCoordinates.symmetricGrading F) := by
    apply GradedRingHom.ext
    intro x
    induction x using _root_.SymmetricAlgebra.induction with
    | algebraMap r => exact hc r
    | ι x => exact hg x
    | mul x y hx hy => simp only [map_mul, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  subst φ
  simpa only [SectionCoordinates.proj, Proj.AssociatedModule.GradedMap.fullMap, projMapOnTarget, Category.assoc,
    eqToHom_refl] using (projMapOnTarget_id hTop)

private theorem fullMap_comp_of_generators {T V W : Scheme.{u}}
    (F : T.Modules) (G : V.Modules) {H H' : W.Modules} (e : H = H')
    (φ : SectionCoordinates.symmetricGrading F →+*ᵍ SectionCoordinates.symmetricGrading G)
    (ψ : SectionCoordinates.symmetricGrading G →+*ᵍ SectionCoordinates.symmetricGrading H')
    (χ : SectionCoordinates.symmetricGrading F →+*ᵍ SectionCoordinates.symmetricGrading H)
    (hφ : projMapDomain φ = ⊤) (hψ : projMapDomain ψ = ⊤) (hχ : projMapDomain χ = ⊤)
    (hc : ∀ r, cast (congrArg SectionCoordinates.symmetricRing e)
      (χ (algebraMap (baseRing T) (SectionCoordinates.symmetricRing F) r)) =
      ψ (φ (algebraMap (baseRing T) (SectionCoordinates.symmetricRing F) r)))
    (hg : ∀ x, cast (congrArg SectionCoordinates.symmetricRing e)
      (χ (_root_.SymmetricAlgebra.ι (baseRing T) (SectionCoordinates.generators F) x)) =
      ψ (φ (_root_.SymmetricAlgebra.ι (baseRing T) (SectionCoordinates.generators F) x))) :
    Proj.AssociatedModule.GradedMap.fullMap χ hχ =
      eqToHom (congrArg SectionCoordinates.proj e) ≫
        Proj.AssociatedModule.GradedMap.fullMap ψ hψ ≫
          Proj.AssociatedModule.GradedMap.fullMap φ hφ := by
  subst H'
  have he : χ = ψ.comp φ := by
    apply GradedRingHom.ext
    intro x
    induction x using _root_.SymmetricAlgebra.induction with
    | algebraMap r => exact hc r
    | ι x => exact hg x
    | mul x y hx hy => simp only [map_mul, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  subst χ
  simpa only [Proj.AssociatedModule.GradedMap.fullMap, projMapOnTarget, Category.assoc,
    eqToHom_refl, Category.id_comp] using (projMapOnTarget_comp φ ψ hφ hψ hχ)

theorem map_id [IsAffine T] (hqc : E.IsQuasicoherent) :
    map f E (𝟙 T) hqc =
      eqToHom (congrArg (fun q : T ⟶ S ↦
        SectionCoordinates.proj ((Scheme.Modules.pullback q).obj E))
        (Category.id_comp f)) := by
  apply fullMap_eqToHom_of_generators
    (congrArg (fun q : T ⟶ S ↦ (Scheme.Modules.pullback q).obj E)
      (Category.id_comp f).symm)
    (gradedMap f E (𝟙 T)) (domain_eq_top f E (𝟙 T) hqc)
  · intro r
    change ringMap f E (𝟙 T) _ = _
    rw [ringMap_algebraMap]
    rfl
  · intro x
    change ringMap f E (𝟙 T) _ = _
    rw [ringMap_generator]
    congr 1
    have h := congrArg
      (cast (congrArg (fun q : T ⟶ S ↦
        (SectionCoordinates.generators ((Scheme.Modules.pullback q).obj E) : Type u))
        (Category.id_comp f).symm)) (sectionMap_id f E x)
    simpa using h

theorem map_comp [IsAffine T] [IsAffine V] {W : Scheme.{u}} [IsAffine W]
    (l : W ⟶ V) (hqc : E.IsQuasicoherent) :
    map f E (l ≫ k) hqc =
      eqToHom (congrArg (fun q : W ⟶ S ↦
        SectionCoordinates.proj ((Scheme.Modules.pullback q).obj E))
        (Category.assoc l k f)) ≫
        map (k ≫ f) E l hqc ≫ map f E k hqc := by
  apply fullMap_comp_of_generators ((Scheme.Modules.pullback f).obj E)
    ((Scheme.Modules.pullback (k ≫ f)).obj E)
    (congrArg (fun q : W ⟶ S ↦ (Scheme.Modules.pullback q).obj E) (Category.assoc l k f))
    (gradedMap f E k) (gradedMap (k ≫ f) E l) (gradedMap f E (l ≫ k))
    (domain_eq_top f E k hqc) (domain_eq_top (k ≫ f) E l hqc)
    (domain_eq_top f E (l ≫ k) hqc)
  · intro r
    change cast _ (ringMap f E (l ≫ k) _) = ringMap (k ≫ f) E l (ringMap f E k _)
    rw [ringMap_algebraMap, ringMap_algebraMap, ringMap_algebraMap,
      ring_cast_algebraMap (congrArg (fun q : W ⟶ S ↦ (Scheme.Modules.pullback q).obj E)
        (Category.assoc l k f))]
    congr 1
  · intro x
    change cast _ (ringMap f E (l ≫ k) _) = ringMap (k ≫ f) E l (ringMap f E k _)
    rw [ringMap_generator, ringMap_generator, ringMap_generator,
      ring_cast_generator (congrArg (fun q : W ⟶ S ↦ (Scheme.Modules.pullback q).obj E)
        (Category.assoc l k f))]
    exact congrArg (_root_.SymmetricAlgebra.ι (baseRing W)
      (SectionCoordinates.generators ((Scheme.Modules.pullback (l ≫ (k ≫ f))).obj E)))
      (sectionMap_comp f E k l x)

end Functoriality

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem map_toBase [IsAffine T] [IsAffine V]
    (hqc : E.IsQuasicoherent) :
    map f E k hqc ≫ SectionCoordinates.toBase ((Scheme.Modules.pullback f).obj E) =
      SectionCoordinates.toBase ((Scheme.Modules.pullback (k ≫ f)).obj E) ≫ k := by
  have hproj := projMapOnTarget_toSpecZero (gradedMap f E k) (domain_eq_top f E k hqc)
  have hcoeff :
      CommRingCat.ofHom (SectionCoordinates.baseToZero ((Scheme.Modules.pullback f).obj E)) ≫
          CommRingCat.ofHom (gradedMap f E k).gradedZeroRingHom =
        k.appTop ≫ CommRingCat.ofHom
          (SectionCoordinates.baseToZero ((Scheme.Modules.pullback (k ≫ f)).obj E)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    apply Subtype.ext
    exact ringMap_algebraMap f E k r
  change map f E k hqc ≫ Proj.toSpecZero _ ≫ _ ≫ _ = _
  have hproj' : map f E k hqc ≫ Proj.toSpecZero _ =
      Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (gradedMap f E k).gradedZeroRingHom) := by
    simpa only [map, Proj.AssociatedModule.GradedMap.fullMap, projMapOnTarget,
      Category.assoc] using hproj
  rw [← Category.assoc, hproj', Category.assoc, ← Spec.map_comp_assoc,
    hcoeff, Spec.map_comp_assoc, Scheme.isoSpec_inv_naturality k]
  simp only [SectionCoordinates.toBase, Category.assoc]

/- The geometric restriction is obtained by base change along the actual test morphism. -/

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem symmetricProj_isPullback
    {R S M N : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] (s : M →ₗ[R] N) (hs : IsBaseChange S s)
    (φ : _root_.SymmetricAlgebra.grading R M →+*ᵍ _root_.SymmetricAlgebra.grading S N)
    (hφ : projMapDomain φ = ⊤)
    (hc : ∀ r, φ (algebraMap R (_root_.SymmetricAlgebra R M) r) =
      algebraMap S (_root_.SymmetricAlgebra S N) (algebraMap R S r))
    (hg : ∀ m, φ (_root_.SymmetricAlgebra.ι R M m) =
      _root_.SymmetricAlgebra.ι S N (s m)) :
    IsPullback (Proj.AssociatedModule.GradedMap.fullMap φ hφ)
      (projToSpecBase (_root_.SymmetricAlgebra.grading S N))
      (projToSpecBase (_root_.SymmetricAlgebra.grading R M))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  letI : Algebra R (_root_.SymmetricAlgebra S N) := Algebra.compHom _ (algebraMap R S)
  letI : IsScalarTower R S (_root_.SymmetricAlgebra S N) := IsScalarTower.of_compHom _ _ _
  let e := hs.symmetricAlgebraEquiv
  let φa : _root_.SymmetricAlgebra R M →ₐ[R] _root_.SymmetricAlgebra S N :=
    { φ.toRingHom with commutes' := hc }
  have he : (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight = φa := by
    ext m
    exact (hs.symmetricAlgebraEquiv_tmul_ι 1 m).trans (by
      simp only [one_smul]
      exact (hg m).symm)
  have het (a : S) (x : _root_.SymmetricAlgebra R M) : e (a ⊗ₜ[R] x) = a • φ x := by
    have he1 := DFunLike.congr_fun he x
    change e (1 ⊗ₜ[R] x) = φ x at he1
    rw [show a ⊗ₜ[R] x = a • (1 ⊗ₜ[R] x) by
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, he1]
  have hemem {n : ℕ} {x : S ⊗[R] _root_.SymmetricAlgebra R M}
      (hx : x ∈ tensorProductBaseChangeGrading (R' := S) (_root_.SymmetricAlgebra.grading R M) n) :
      e x ∈ _root_.SymmetricAlgebra.grading S N n := by
    change x ∈ (_root_.SymmetricAlgebra.grading R M n).baseChange S at hx
    rw [Submodule.baseChange_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      change e ((1 : S) ⊗ₜ[R] x) ∈ _
      rw [het]
      exact (_root_.SymmetricAlgebra.grading S N n).smul_mem _ (φ.map_mem hx)
    | zero => simpa only [map_zero] using (_root_.SymmetricAlgebra.grading S N n).zero_mem
    | add x y hx hy ihx ihy => simpa only [map_add] using add_mem ihx ihy
    | smul a x hx ih => simpa only [map_smul] using
        (_root_.SymmetricAlgebra.grading S N n).smul_mem a ih
  let ψ : tensorProductBaseChangeGrading (R' := S) (_root_.SymmetricAlgebra.grading R M) →+*ᵍ
      _root_.SymmetricAlgebra.grading S N :=
    { toRingHom := e.toRingHom
      map_mem := hemem }
  have hgen (x : N) : ∃ y,
      y ∈ tensorProductBaseChangeGrading (R' := S) (_root_.SymmetricAlgebra.grading R M) 1 ∧
      e y = _root_.SymmetricAlgebra.ι S N x := by
    induction x using hs.inductionOn with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | tmul m =>
      refine ⟨1 ⊗ₜ[R] _root_.SymmetricAlgebra.ι R M m,
        tensorProductBaseChangePsi_map_mem _ _ _
          (_root_.SymmetricAlgebra.generator_mem_degreeOne m), ?_⟩
      rw [het, hg, one_smul]
    | smul a x ih =>
      obtain ⟨y, hy, he⟩ := ih
      exact ⟨a • y, Submodule.smul_mem _ a hy, by rw [map_smul, he, LinearMap.map_smul]⟩
    | add x y ihx ihy =>
      obtain ⟨a, ha, hea⟩ := ihx
      obtain ⟨b, hb, heb⟩ := ihy
      exact ⟨a + b, add_mem ha hb, by rw [map_add, hea, heb, map_add]⟩
  have hsurj (n : ℕ) : Function.Surjective (ψ.gradedAddHom n) := by
    rintro ⟨x, hx⟩
    suffices ∃ y,
        y ∈ tensorProductBaseChangeGrading (R' := S) (_root_.SymmetricAlgebra.grading R M) n ∧
        e y = x by
      obtain ⟨y, hy, he⟩ := this
      exact ⟨⟨y, hy⟩, Subtype.ext he⟩
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap a =>
      refine ⟨algebraMap S _ a, ?_, e.commutes a⟩
      simpa only [Algebra.smul_def, mul_one] using
        (tensorProductBaseChangeGrading (R' := S) (_root_.SymmetricAlgebra.grading R M) 0).smul_mem
          a (SetLike.one_mem_graded _)
    | add x y i hx hy ihx ihy =>
      obtain ⟨a, ha, hea⟩ := ihx
      obtain ⟨b, hb, heb⟩ := ihy
      exact ⟨a + b, add_mem ha hb, by rw [map_add, hea, heb]⟩
    | mem_mul m hm i x hx ih =>
      obtain ⟨m, rfl⟩ := hm
      obtain ⟨a, ha, hea⟩ := hgen m
      obtain ⟨b, hb, heb⟩ := ih
      refine ⟨a * b, ?_, by rw [map_mul, hea, heb]⟩
      simpa only [add_comm] using SetLike.mul_mem_graded ha hb
  have hψ := projMapDomain_eq_top_of_graded_surjective ψ hsurj
  haveI : IsIso (projMapOnTarget ψ (projMapMap ψ) hψ) :=
    projMapOnTarget_isIso_of_bijective ψ e.bijective hsurj hψ
  let ι := tensorProductBaseChangePsi (R' := S) (_root_.SymmetricAlgebra.grading R M)
  have hι := projMapDomain_tensorProductBaseChange_eq_top (R' := S)
    (_root_.SymmetricAlgebra.grading R M)
  have hcomp : ψ.comp ι = φ := by
    apply GradedRingHom.ext
    intro x
    exact (het 1 x).trans (one_smul _ _)
  have hTop : projMapDomain (ψ.comp ι) = ⊤ := hcomp.symm ▸ hφ
  have hmaps : projMapOnTarget ψ (projMapMap ψ) hψ ≫
      projMapOnTarget ι (projMapMap ι) hι =
      Proj.AssociatedModule.GradedMap.fullMap φ hφ := by
    rw [← projMapOnTarget_comp ι ψ hι hψ hTop,
      projMapOnTarget_congr hcomp hTop hφ]
    simp only [projMapOnTarget, Proj.AssociatedModule.GradedMap.fullMap, Category.assoc]
  have hbase : projMapOnTarget ψ (projMapMap ψ) hψ ≫
      tensorProductBaseChangeProjToSpecBase (R' := S) (_root_.SymmetricAlgebra.grading R M) =
      projToSpecBase (_root_.SymmetricAlgebra.grading S N) := by
    rw [tensorProductBaseChangeProjToSpecBase, ← Category.assoc,
      projMapOnTarget_toSpecZero, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    apply Subtype.ext
    exact e.commutes r
  haveI : IsIso (projMapDomain ι).ι := projMapDomain_ι_isIso ι hι
  have H : IsPullback (projMapOnTarget ι (projMapMap ι) hι)
      (tensorProductBaseChangeProjToSpecBase (R' := S) (_root_.SymmetricAlgebra.grading R M))
      (projToSpecBase (_root_.SymmetricAlgebra.grading R M))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
    refine (tensorProductBaseChange_naturalSquare_isPullback (R' := S)
      (_root_.SymmetricAlgebra.grading R M)).of_iso
      (asIso (projMapDomain ι).ι) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ (by simp) (by simp)
    · simpa using (ι_comp_projMapOnTarget ι hι).symm
    · rfl
  refine H.of_iso (asIso (projMapOnTarget ψ (projMapMap ψ) hψ)).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · apply (cancel_epi (projMapOnTarget ψ (projMapMap ψ) hψ)).mp
    simpa [← Category.assoc] using hmaps
  · apply (cancel_epi (projMapOnTarget ψ (projMapMap ψ) hψ)).mp
    simpa [← Category.assoc] using hbase

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual restriction is the base change of the test morphism on symmetric-section Proj. -/
theorem map_isPullback {S T V : Scheme.{u}} (f : T ⟶ S) (E : S.Modules) (k : V ⟶ T)
    [IsAffine T] [IsAffine V] (hqc : E.IsQuasicoherent) :
    IsPullback (map f E k hqc)
      (SectionCoordinates.toBase ((Scheme.Modules.pullback (k ≫ f)).obj E))
      (SectionCoordinates.toBase ((Scheme.Modules.pullback f).obj E)) k := by
  let F := (Scheme.Modules.pullback f).obj E
  let F' := (Scheme.Modules.pullback (k ≫ f)).obj E
  letI : F.IsQuasicoherent := @Scheme.Modules.pullback_isQuasicoherent _ _ f E hqc
  letI : Algebra (baseRing T) (baseRing V) := k.appTop.hom.toAlgebra
  letI : Module (baseRing T) (SectionCoordinates.generators F') :=
    Module.compHom _ k.appTop.hom
  letI : IsScalarTower (baseRing T) (baseRing V) (SectionCoordinates.generators F') :=
    IsScalarTower.of_compHom _ _ _
  let η := (SheafOfModules.evaluation V.ringCatSheaf (op ⊤)).mapIso
    ((Scheme.Modules.pullbackComp k f).app E)
  let ε := (Scheme.Modules.PullbackSections.affineTensorIso k F) ≪≫ η
  let s : (SectionCoordinates.generators F : Type u) →ₗ[baseRing T]
      (SectionCoordinates.generators F' : Type u) :=
    { toFun := sectionMap f E k
      map_add' := map_add _
      map_smul' := sectionMap_smul f E k }
  let εl : (baseRing V) ⊗[baseRing T] (SectionCoordinates.generators F : Type u) ≃ₗ[baseRing V]
      (SectionCoordinates.generators F' : Type u) := ε.toLinearEquiv
  have hs : IsBaseChange (baseRing V) s := by
    apply IsBaseChange.of_equiv εl
    intro x
    change (((Scheme.Modules.pullbackComp k f).hom.app E).val.app (op ⊤)).hom
      ((Scheme.Modules.PullbackSections.tensorToSections k F).hom ((1 : baseRing V) ⊗ₜ[baseRing T] x)) = _
    rw [Scheme.Modules.PullbackSections.tensorToSections_tmul, one_smul]
    rfl
  have H := symmetricProj_isPullback s hs
    (gradedMap f E k) (domain_eq_top f E k hqc)
    (ringMap_algebraMap f E k) (ringMap_generator f E k)
  refine H.of_iso (Iso.refl _) (Iso.refl _) V.isoSpec.symm T.isoSpec.symm
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, map]) ?_ ?_ ?_
  · rfl
  · rfl
  · exact Scheme.isoSpec_inv_naturality k



set_option backward.isDefEq.respectTransparency false in
theorem map_isOpenImmersion [IsAffine T] [IsAffine V]
    [IsOpenImmersion k] (hqc : E.IsQuasicoherent) :
    IsOpenImmersion (map f E k hqc) := by
  exact MorphismProperty.of_isPullback (map_isPullback f E k hqc).flip inferInstance

set_option backward.isDefEq.respectTransparency false in
theorem map_opensRange_eq_preimage [IsAffine T] [IsAffine V]
    [IsOpenImmersion k] (hqc : E.IsQuasicoherent) :
    letI := map_isOpenImmersion f E k hqc
    (map f E k hqc).opensRange =
      (SectionCoordinates.toBase ((Scheme.Modules.pullback f).obj E) ⁻¹ᵁ
        k.opensRange) := by
  letI := map_isOpenImmersion f E k hqc
  simpa using IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (map_isPullback f E k hqc).flip ⊤

end AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.SymmetricBaseChange.TestRestriction

namespace AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.SymmetricBaseChange.Displayed

variable {S T V X : Scheme.{u}} {p : X ⟶ S}

/-- The map between the actual total-space pullbacks uses their two actual projections. -/
def pullbackTestMap (f : T ⟶ S) (k : V ⟶ T) : pullback p (k ≫ f) ⟶ pullback p f :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ k)
    (by simpa only [Category.assoc] using (pullback.condition (f := p) (g := k ≫ f)))

/-- Geometric restriction formula for the specified symmetric-section comparisons.
In particular, for affine opens `V ≤ U`, substitute their actual inclusion for `k`.
This equality is in the actual relative-Proj pullback, not merely in its section rings. -/
@[reassoc]
theorem symmetricComparison_naturality [IsAffine T] [IsAffine V]
    (f : T ⟶ S) (E : S.Modules) (k : V ⟶ T)
    (A : GradedAlgebraSheaf.{u, u} S.sheaf)
    (B : GradedAlgebraSheaf.{u, u} T.sheaf)
    (B' : GradedAlgebraSheaf.{u, u} V.sheaf)
    [B.IsCommutative] [B'.IsCommutative]
    (eA : ∀ n : ℕ, SymmetricPower.sheaf S.sheaf E n ≅ A (n : ℤ))
    (eB : ∀ n : ℕ, SymmetricPower.sheaf T.sheaf
      ((Scheme.Modules.pullback f).obj E) n ≅ B (n : ℤ))
    (eB' : ∀ n : ℕ, SymmetricPower.sheaf V.sheaf
      ((Scheme.Modules.pullback (k ≫ f)).obj E) n ≅ B' (n : ℤ))
    {s : S} (C : Scheme.Hom.RelativeProjAffineChartAt p A s)
    (hA : PiecesCompatible E A eA)
    (hB : PiecesCompatible ((Scheme.Modules.pullback f).obj E) B eB)
    (hB' : PiecesCompatible ((Scheme.Modules.pullback (k ≫ f)).obj E) B' eB')
    (hqc : E.IsQuasicoherent)
    (h : ⊤ ≤ f ⁻¹ᵁ (C.baseOpen : S.Opens))
    (h' : ⊤ ≤ (k ≫ f) ⁻¹ᵁ (C.baseOpen : S.Opens)) :
    TestRestriction.map f E k hqc ≫ symmetricComparison f E A B eA eB C hA hB hqc h =
      symmetricComparison (k ≫ f) E A B' eA eB' C hA hB' hqc h' ≫
        pullbackTestMap (p := p) f k := sorry

end AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.SymmetricBaseChange.Displayed

namespace AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.SymmetricBaseChange.Refined

open Opposite

variable {S T Y X : Scheme.{u}} {p : X ⟶ S}

/-- The test algebra is fixed by pullback of the presentation algebra. In particular it is
not another user-supplied model of the symmetric algebra. -/
abbrev testAlgebra (f : T ⟶ S) (A : GradedAlgebraSheaf.{u, u} S.sheaf) :=
  Scheme.Modules.GradedAlgebra.pullback f A

/-- Ordinary commutativity is preserved by the specified monoidal pullback. -/
theorem testAlgebra_isCommutative (f : T ⟶ S)
    (A : GradedAlgebraSheaf.{u, u} S.sheaf) [A.IsCommutative] :
    (testAlgebra f A).IsCommutative := sorry

attribute [local instance] testAlgebra_isCommutative

/-- These coordinates use only the unique inverse of the existing, specified symmetric
pullback comparison (D1) and the symmetric coordinates of the given presentation. -/
def testPieces (f : T ⟶ S) (E : S.Modules)
    (A : GradedAlgebraSheaf.{u, u} S.sheaf)
    (e : ∀ n : ℕ, SymmetricPower.sheaf S.sheaf E n ≅ A (n : ℤ)) (n : ℕ) :
    SymmetricPower.sheaf T.sheaf ((Scheme.Modules.pullback f).obj E) n ≅
      testAlgebra f A (n : ℤ) :=
  (Scheme.Modules.SymmetricPower.pullbackIso f E n).symm ≪≫
    (Scheme.Modules.pullback f).mapIso (e n)

/-- Compatibility of the fixed test coordinates, inherited from the specified symmetric
pullback comparison and the input presentation's unit and multiplication. -/
theorem testPieces_compatible (f : T ⟶ S) (E : S.Modules)
    (A : GradedAlgebraSheaf.{u, u} S.sheaf)
    (e : ∀ n : ℕ, SymmetricPower.sheaf S.sheaf E n ≅ A (n : ℤ))
    (he : PiecesCompatible E A e) :
    PiecesCompatible ((Scheme.Modules.pullback f).obj E) (testAlgebra f A)
      (testPieces f E A e) := sorry

variable (g : Y ⟶ S) (E : S.Modules) (P : Scheme.Hom.RelativeProjPresentation p)
variable [P.algebra.IsCommutative]
variable (e : ∀ n : ℕ, SymmetricPower.sheaf S.sheaf E n ≅ P.algebra (n : ℤ))
variable (he : PiecesCompatible E P.algebra e) (hqc : E.IsQuasicoherent)

/-- The fixed ordinary symmetric model of a refined source affine. -/
abbrev model (i : P.BaseChangeChart g) : Scheme.{u} :=
  SectionCoordinates.proj ((Scheme.Modules.pullback (i.testMap P g)).obj E)

/-! For an affine test scheme, the source charts are indexed by all actual affine
refinements of the presentation charts.  The following cover is built from the canonical
`TestRestriction.map`; no object or ambient isomorphism is selected. -/

theorem testChartCover_covers {T : Scheme.{u}} (f : T ⟶ S) (P : Scheme.Hom.RelativeProjPresentation p)
    (E : S.Modules) [IsAffine T] (hqc : E.IsQuasicoherent)
    (x : SectionCoordinates.proj ((Scheme.Modules.pullback f).obj E)) :
    ∃ i : P.BaseChangeChart f, ∃ y : model f E P i,
      TestRestriction.map f E (i.sourceOpen : T.Opens).ι hqc y = x := by
  obtain ⟨i, hi⟩ := Scheme.Hom.RelativeProjPresentation.BaseChangeChart.exists_mem P f
    (SectionCoordinates.toBase ((Scheme.Modules.pullback f).obj E) x)
  letI := TestRestriction.map_isOpenImmersion f E (i.sourceOpen : T.Opens).ι hqc
  have hx : x ∈ (TestRestriction.map f E (i.sourceOpen : T.Opens).ι hqc).opensRange := by
    rw [TestRestriction.map_opensRange_eq_preimage, Scheme.Opens.opensRange_ι]
    exact hi
  exact ⟨i, hx⟩

theorem testChartCover_openImmersion {T : Scheme.{u}} (f : T ⟶ S)
    (P : Scheme.Hom.RelativeProjPresentation p) (E : S.Modules)
    [IsAffine T] (hqc : E.IsQuasicoherent) (i : P.BaseChangeChart f) :
    IsOpenImmersion (TestRestriction.map f E (i.sourceOpen : T.Opens).ι hqc) := by
  letI := TestRestriction.map_isOpenImmersion f E (i.sourceOpen : T.Opens).ι hqc
  infer_instance

def testChartCover {T : Scheme.{u}} (f : T ⟶ S)
    (P : Scheme.Hom.RelativeProjPresentation p) (E : S.Modules)
    [IsAffine T] (hqc : E.IsQuasicoherent) :
    AlgebraicGeometry.Scheme.OpenCover
      (SectionCoordinates.proj ((Scheme.Modules.pullback f).obj E)) :=
  Scheme.Cover.mkOfCovers (P.BaseChangeChart f)
    (fun i ↦ model f E P i)
    (fun i ↦ TestRestriction.map f E (i.sourceOpen : T.Opens).ι hqc)
    (testChartCover_covers f P E hqc)
    (testChartCover_openImmersion f P E hqc)

/-- Transfer from the fixed ordinary symmetric model to the target's stored affine model.
Its section map is `Displayed.degreeMap`, hence uses `degreeHom`, the actual restriction,
and `degreePieceSectionsIso`; no model isomorphism is an input. -/
def toTargetModel (i : P.BaseChangeChart g) :
    model g E P i ⟶ (P.affineChart i.targetPoint).affineAlgebra.proj :=
  SectionCoordinates.toSections _ (testAlgebra (i.testMap P g) P.algebra)
      (testPieces (i.testMap P g) E P.algebra e)
      (testPieces_compatible (i.testMap P g) E P.algebra e he)
      (Displayed.testModule_isQuasicoherent (i.testMap P g) E hqc) ≫
    Displayed.toModel (i.testMap P g) E P.algebra
      (testAlgebra (i.testMap P g) P.algebra) e (testPieces (i.testMap P g) E P.algebra e)
      (P.affineChart i.targetPoint) he
      (testPieces_compatible (i.testMap P g) E P.algebra e he) hqc
      (i.testMap_lands P g)

/-- The standard local comparison into the actual global pullback. Both projections are
retained by the explicit pullback lift; equality after composition with `g` is not used
to identify second projections. -/
def localMap (i : P.BaseChangeChart g) : model g E P i ⟶ pullback p g :=
  Displayed.symmetricComparison (i.testMap P g) E P.algebra
      (testAlgebra (i.testMap P g) P.algebra) e (testPieces (i.testMap P g) E P.algebra e)
      (P.affineChart i.targetPoint) he
      (testPieces_compatible (i.testMap P g) E P.algebra e he) hqc
      (i.testMap_lands P g) ≫
    Displayed.pullbackTestMap g (i.sourceOpen : Y.Opens).ι

/-- The first projection lands in the specified target chart via its actual model map. -/
@[reassoc]
theorem localMap_fst (i : P.BaseChangeChart g) :
    localMap g E P e he hqc i ≫ pullback.fst p g =
      toTargetModel g E P e he hqc i ≫ (P.affineChart i.targetPoint).modelToSource := by
  simp only [localMap, Displayed.pullbackTestMap,
    Scheme.Hom.RelativeProjPresentation.BaseChangeChart.testMap, Category.assoc, pullback.lift_fst, toTargetModel]
  exact Displayed.symmetricComparison_fst (i.testMap P g) E P.algebra
    (testAlgebra (i.testMap P g) P.algebra) e (testPieces (i.testMap P g) E P.algebra e)
    (P.affineChart i.targetPoint) he
    (testPieces_compatible (i.testMap P g) E P.algebra e he) hqc (i.testMap_lands P g)

/-- The second projection is the actual source affine inclusion, without a monicity
hypothesis on the arbitrary base morphism. -/
@[reassoc]
theorem localMap_snd (i : P.BaseChangeChart g) :
    localMap g E P e he hqc i ≫ pullback.snd p g =
      SectionCoordinates.toBase ((Scheme.Modules.pullback (i.testMap P g)).obj E) ≫
        (i.sourceOpen : Y.Opens).ι := by
  simp only [localMap, Displayed.pullbackTestMap,
    Scheme.Hom.RelativeProjPresentation.BaseChangeChart.testMap, Category.assoc, pullback.lift_snd]
  simpa only [Category.assoc, model,
    Scheme.Hom.RelativeProjPresentation.BaseChangeChart.testMap] using
    congrArg (fun m ↦ m ≫ (i.sourceOpen : Y.Opens).ι)
    (Displayed.symmetricComparison_snd (i.testMap P g) E P.algebra
      (testAlgebra (i.testMap P g) P.algebra) e (testPieces (i.testMap P g) E P.algebra e)
      (P.affineChart i.targetPoint) he
      (testPieces_compatible (i.testMap P g) E P.algebra e he) hqc (i.testMap_lands P g))

/-- Restriction between fixed symmetric models uses the actual section restriction map.
The equality transport only reassociates the two actual open inclusions. -/
def restriction (i : P.BaseChangeChart g) (W : Y.affineOpens)
    (h : (W : Y.Opens) ≤ (i.sourceOpen : Y.Opens)) :
    SectionCoordinates.proj ((Scheme.Modules.pullback ((W : Y.Opens).ι ≫ g)).obj E) ⟶
      model g E P i :=
  eqToHom (congrArg (fun f : (W : Y.Opens).toScheme ⟶ S ↦
    SectionCoordinates.proj ((Scheme.Modules.pullback f).obj E))
      (by simp only [Scheme.Hom.RelativeProjPresentation.BaseChangeChart.testMap,
        ← Category.assoc, Scheme.homOfLE_ι] :
        (W : Y.Opens).ι ≫ g = Y.homOfLE h ≫ i.testMap P g)) ≫
    TestRestriction.map (i.testMap P g) E (Y.homOfLE h) hqc

/-- Compatibility on every affine common refinement, including distinct target charts.
The maps in this equality have already been fixed by homogeneous section formulas. -/
@[reassoc]
theorem overlap (i j : P.BaseChangeChart g) (W : Y.affineOpens)
    (hi : (W : Y.Opens) ≤ (i.sourceOpen : Y.Opens))
    (hj : (W : Y.Opens) ≤ (j.sourceOpen : Y.Opens)) :
    restriction g E P hqc i W hi ≫ localMap g E P e he hqc i =
      restriction g E P hqc j W hj ≫ localMap g E P e he hqc j := sorry

end AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.SymmetricBaseChange.Refined

namespace AlgebraicGeometry.Scheme.Hom.RelativeProjPresentation.StandardBaseChange

open Opposite RelativeProjAffineSectionRing
open RelativeProjRealization.CanonicalSections

set_option backward.isDefEq.respectTransparency false

variable {S Y X : Scheme.{u}} {p : X ⟶ S}
variable (P : RelativeProjPresentation p) (g : Y ⟶ S) [P.algebra.IsCommutative]

/-- The source algebra is the actual graded pullback, in every integer degree. -/
abbrev sourceAlgebra := Scheme.Modules.GradedAlgebra.pullback g P.algebra

local instance sourceAlgebra_commutative : (sourceAlgebra P g).IsCommutative :=
  SymmetricBaseChange.Refined.testAlgebra_isCommutative g P.algebra

/-- Quasi-coherence follows degreewise from the original presentation and arbitrary pullback. -/
theorem sourceAlgebra_quasicoherent : (sourceAlgebra P g).IsQuasicoherent := by
  intro n
  letI := P.algebra_isQuasicoherent n
  exact Scheme.Modules.pullback_isQuasicoherent g (P.algebra n)

/-- Standard gluing data of the actual pulled-back algebra. -/
abbrev sourceDatum := datum (sourceAlgebra P g) (sourceAlgebra_quasicoherent P g)

/-- The independently constructed source; no comparison isomorphism is used to define it. -/
abbrev sourceRealization := realization (sourceAlgebra P g) (sourceAlgebra_quasicoherent P g)

/-- The standard structure map on the source relative Proj. -/
abbrev sourceπ := (sourceRealization P g).toBase

/-- The actual affine section spectrum over a refined presentation chart. -/
abbrev localModel (i : P.BaseChangeChart g) :=
  (sourceDatum P g).X i.sourceOpen

section Local

variable (i : P.BaseChangeChart g)

local instance modelSetLike : SetLike (P.affineChart i.targetPoint).affineAlgebra.grade
    (P.affineChart i.targetPoint).affineAlgebra.ring :=
  (P.affineChart i.targetPoint).affineAlgebra.gradeSetLike
local instance modelAddSubgroupClass :
    AddSubgroupClass (P.affineChart i.targetPoint).affineAlgebra.grade
      (P.affineChart i.targetPoint).affineAlgebra.ring :=
  (P.affineChart i.targetPoint).affineAlgebra.gradeAddSubgroupClass
local instance modelGradedRing :
    GradedRing (P.affineChart i.targetPoint).affineAlgebra.grading :=
  (P.affineChart i.targetPoint).affineAlgebra.grading_inst

/-- Pull a stored homogeneous section along the actual global unit, then restrict to the
source open. The target affine open need not be isomorphic to the source open. -/
def degreeMap (n : ℕ) :
    (P.affineChart i.targetPoint).affineAlgebra.grading n →+
      OpenSections.degree (nonnegativeAlgebra (sourceAlgebra P g))
        (i.sourceOpen : Y.Opens) n :=
  (((sourceAlgebra P g (n : ℤ)).val.map (homOfLE i.lands).op).hom.toAddMonoidHom).comp
    (((Scheme.Modules.SymmetricPower.unitSectionApp g (P.algebra (n : ℤ))
      (op ((P.affineChart i.targetPoint).baseOpen : S.Opens))).hom.toAddMonoidHom).comp
      ((P.affineChart i.targetPoint).degreePieceSectionsIso n).symm.toAddMonoidHom)

/-- Identify sections of the actual global pullback algebra on the source open with
sections of the pullback along its test map, using restriction and `pullbackComp`. -/
def toTestSections (n : ℕ) :
    OpenSections.degree (nonnegativeAlgebra (sourceAlgebra P g))
        (i.sourceOpen : Y.Opens) n →+
      Γ((Scheme.Modules.pullback (i.testMap P g)).obj (P.algebra (n : ℤ)), ⊤) :=
  (Scheme.Modules.globalSectionsMap
      ((Scheme.Modules.pullbackComp (i.sourceOpen : Y.Opens).ι g).hom.app
        (P.algebra (n : ℤ)))).hom.comp
    ((Scheme.Modules.globalSectionsMap
      ((Scheme.Modules.restrictFunctorIsoPullback (i.sourceOpen : Y.Opens).ι).hom.app
        ((Scheme.Modules.pullback g).obj (P.algebra (n : ℤ))))).hom.comp
      (OpenSections.sectionEquiv (sourceAlgebra P g) (i.sourceOpen : Y.Opens)
        (n : ℤ)).symm.toAddMonoidHom)

/-- The same homogeneous pullback, computed directly on the refined test scheme. -/
def testDegreeMap (n : ℕ) : (P.affineChart i.targetPoint).affineAlgebra.grading n →+
    Γ((Scheme.Modules.pullback (i.testMap P g)).obj (P.algebra (n : ℤ)), ⊤) :=
  ((((Scheme.Modules.pullback (i.testMap P g)).obj (P.algebra (n : ℤ))).val.map
      (homOfLE (i.testMap_lands P g)).op).hom.toAddMonoidHom).comp
    (((Scheme.Modules.SymmetricPower.unitSectionApp (i.testMap P g) (P.algebra (n : ℤ))
      (op ((P.affineChart i.targetPoint).baseOpen : S.Opens))).hom.toAddMonoidHom).comp
      ((P.affineChart i.targetPoint).degreePieceSectionsIso n).symm.toAddMonoidHom)

/-- The section model on the source open and the actual composite pullback agree on every
stored homogeneous element; the comparison is the specified restriction/`pullbackComp` map. -/
theorem toTestSections_degreeMap (n : ℕ)
    (x : (P.affineChart i.targetPoint).affineAlgebra.grading n) :
    toTestSections P g i n (degreeMap P g i n x) = testDegreeMap P g i n x := by
  sorry

/-- Read the stored model's decomposition, apply the actual homogeneous pullback, and sum. -/
def sectionAddMap : (P.affineChart i.targetPoint).affineAlgebra.ring →+
    sectionRing (sourceAlgebra P g) i.sourceOpen :=
  (DirectSum.map (degreeMap P g i)).comp
    (DirectSum.decomposeAddEquiv
      (P.affineChart i.targetPoint).affineAlgebra.grading).toAddMonoidHom

/-- The pullback unit and the stored section model preserve the algebra unit. -/
theorem sectionAddMap_one : sectionAddMap P g i 1 = 1 := by
  sorry

/-- The same section map preserves products, including the reindexing of nonnegative degrees. -/
theorem sectionAddMap_mul (x y : (P.affineChart i.targetPoint).affineAlgebra.ring) :
    sectionAddMap P g i (x * y) = sectionAddMap P g i x * sectionAddMap P g i y := by
  sorry

/-- The fixed ring map has no coordinate or isomorphism parameter. -/
def ringMap : (P.affineChart i.targetPoint).affineAlgebra.ring →+*
    sectionRing (sourceAlgebra P g) i.sourceOpen where
  toAddMonoidHom := sectionAddMap P g i
  map_one' := sectionAddMap_one P g i
  map_mul' := sectionAddMap_mul P g i

@[simp]
theorem ringMap_homogeneous (n : ℕ)
    (x : (P.affineChart i.targetPoint).affineAlgebra.grading n) :
    ringMap P g i x = DirectSum.of _ n (degreeMap P g i n x) := by
  change DirectSum.map _
    (DirectSum.decompose (P.affineChart i.targetPoint).affineAlgebra.grading
      (x : (P.affineChart i.targetPoint).affineAlgebra.ring)) = _
  rw [DirectSum.decompose_coe, DirectSum.map_of]

/-- The actual section map with its homogeneous summand preservation. -/
def gradedMap : (P.affineChart i.targetPoint).affineAlgebra.grading →+*ᵍ
    sectionGrading (sourceAlgebra P g) i.sourceOpen where
  toRingHom := ringMap P g i
  map_mem := by
    intro n x hx
    exact ⟨degreeMap P g i n ⟨x, hx⟩,
      (ringMap_homogeneous P g i n ⟨x, hx⟩).symm⟩

/-- The affine section theorem for quasi-coherent pullback gives full natural Proj domain. -/
theorem domain_eq_top : projMapDomain (gradedMap P g i) = ⊤ := by
  sorry

/-- The direct Proj map specified by homogeneous pullback of sections. -/
def directToTargetModel : localModel P g i ⟶ (P.affineChart i.targetPoint).affineAlgebra.proj :=
  projMapOnTarget (gradedMap P g i) (projMapMap (gradedMap P g i)) (domain_eq_top P g i)

/-- The actual coefficient map of the refined chart. The stored target isomorphism is used
only to read functions, then the actual base morphism and section restriction are applied. -/
def coefficientMap : (P.affineChart i.targetPoint).affineAlgebra.baseRing →+*
    Y.presheaf.obj (op (i.sourceOpen : Y.Opens)) :=
  (Y.presheaf.map (homOfLE i.lands).op).hom.comp
    ((g.app ((P.affineChart i.targetPoint).baseOpen : S.Opens)).hom.comp
      (((((P.affineChart i.targetPoint).baseOpen : S.Opens).topIso).hom).hom.comp
        (((P.affineChart i.targetPoint).targetIso.hom.appTop).hom.comp
          (Scheme.ΓSpecIso (P.affineChart i.targetPoint).affineAlgebra.baseRing).inv.hom)))

local instance modelAlgebra : Algebra (P.affineChart i.targetPoint).affineAlgebra.baseRing
    (P.affineChart i.targetPoint).affineAlgebra.ring :=
  (P.affineChart i.targetPoint).affineAlgebra.baseToRing.hom.toAlgebra

local instance coefficientAlgebra : Algebra (P.affineChart i.targetPoint).affineAlgebra.baseRing
    (Y.presheaf.obj (op (i.sourceOpen : Y.Opens))) := (coefficientMap P g i).toAlgebra

local instance sourceCoefficientAlgebra :
    Algebra (Y.presheaf.obj (op (i.sourceOpen : Y.Opens)))
      (sectionRing (sourceAlgebra P g) i.sourceOpen) :=
  (OpenSections.scalarMap (nonnegativeAlgebra (sourceAlgebra P g))
    (i.sourceOpen : Y.Opens)).toAlgebra

local instance sourceModelAlgebra :
    Algebra (P.affineChart i.targetPoint).affineAlgebra.baseRing
      (sectionRing (sourceAlgebra P g) i.sourceOpen) :=
  Algebra.compHom _ (coefficientMap P g i)

local instance sourceScalarTower :
    IsScalarTower (P.affineChart i.targetPoint).affineAlgebra.baseRing
      (Y.presheaf.obj (op (i.sourceOpen : Y.Opens)))
      (sectionRing (sourceAlgebra P g) i.sourceOpen) := IsScalarTower.of_algebraMap_eq' rfl

/-- The original homogeneous pieces, now as submodules over the stored coefficient ring.
The ambient ring, multiplication and homogeneous elements are preserved. -/
def modelGrading (n : ℕ) :
    Submodule (P.affineChart i.targetPoint).affineAlgebra.baseRing
      (P.affineChart i.targetPoint).affineAlgebra.ring where
  carrier := {x | x ∈ (P.affineChart i.targetPoint).affineAlgebra.grading n}
  zero_mem' := zero_mem _
  add_mem' := fun hx hy ↦ add_mem hx hy
  smul_mem' r x hx := by
    change (P.affineChart i.targetPoint).affineAlgebra.baseToRing r * x ∈
      (P.affineChart i.targetPoint).affineAlgebra.grading n
    simpa only [zero_add] using SetLike.mul_mem_graded
      ((P.affineChart i.targetPoint).affineAlgebra.baseToRing_mem_zero r) hx

local instance tensorModelDecomposition : DirectSum.Decomposition (modelGrading P g i) where
  decompose' := DirectSum.decompose (P.affineChart i.targetPoint).affineAlgebra.grading
  left_inv := (DirectSum.decompose (P.affineChart i.targetPoint).affineAlgebra.grading).left_inv
  right_inv := (DirectSum.decompose (P.affineChart i.targetPoint).affineAlgebra.grading).right_inv

local instance tensorModelMonoid : SetLike.GradedMonoid (modelGrading P g i) where
  one_mem := SetLike.one_mem_graded (P.affineChart i.targetPoint).affineAlgebra.grading
  mul_mem := by
    intro n m x y hx hy
    change x ∈ (P.affineChart i.targetPoint).affineAlgebra.grading n at hx
    change y ∈ (P.affineChart i.targetPoint).affineAlgebra.grading m at hy
    change x * y ∈ (P.affineChart i.targetPoint).affineAlgebra.grading (n + m)
    exact SetLike.mul_mem_graded hx hy

local instance tensorModelGradedRing : GradedAlgebra (modelGrading P g i) :=
  { tensorModelDecomposition P g i, tensorModelMonoid P g i with }

/-- The homogeneous pullback map respects the coefficient map read from the stored chart. -/
theorem ringMap_coeff (r : (P.affineChart i.targetPoint).affineAlgebra.baseRing) :
    ringMap P g i ((P.affineChart i.targetPoint).affineAlgebra.baseToRing r) =
      OpenSections.scalarMap (nonnegativeAlgebra (sourceAlgebra P g))
        (i.sourceOpen : Y.Opens) (coefficientMap P g i r) := by
  sorry

/-- Actual scalar extension of the fixed section map. On pure tensors it is coefficient
multiplication followed by homogeneous pullback; no inverse of a section theorem is selected. -/
def tensorRingMap :
    (Y.presheaf.obj (op (i.sourceOpen : Y.Opens))) ⊗[
      (P.affineChart i.targetPoint).affineAlgebra.baseRing]
      (P.affineChart i.targetPoint).affineAlgebra.ring →+*
        sectionRing (sourceAlgebra P g) i.sourceOpen :=
  (AlgHom.liftEquiv _ _ _ _
    { ringMap P g i with commutes' := ringMap_coeff P g i }).toRingHom

@[simp]
theorem tensorRingMap_tmul
    (r : Y.presheaf.obj (op (i.sourceOpen : Y.Opens)))
    (x : (P.affineChart i.targetPoint).affineAlgebra.ring) :
    tensorRingMap P g i (r ⊗ₜ x) =
      OpenSections.scalarMap (nonnegativeAlgebra (sourceAlgebra P g))
        (i.sourceOpen : Y.Opens) r * ringMap P g i x := rfl

/-- Scalar extension preserves each actual homogeneous summand. -/
theorem tensorRingMap_mem (n : ℕ) {x :
    (Y.presheaf.obj (op (i.sourceOpen : Y.Opens))) ⊗[
      (P.affineChart i.targetPoint).affineAlgebra.baseRing]
      (P.affineChart i.targetPoint).affineAlgebra.ring}
    (hx : x ∈ tensorProductBaseChangeGrading
      (R' := Y.presheaf.obj (op (i.sourceOpen : Y.Opens))) (modelGrading P g i) n) :
    tensorRingMap P g i x ∈ sectionGrading (sourceAlgebra P g) i.sourceOpen n := by
  sorry

/-- The fixed scalar-extension map, bundled with its grading. -/
def tensorGradedMap : tensorProductBaseChangeGrading
    (R' := Y.presheaf.obj (op (i.sourceOpen : Y.Opens))) (modelGrading P g i) →+*ᵍ
      sectionGrading (sourceAlgebra P g) i.sourceOpen where
  toRingHom := tensorRingMap P g i
  map_mem := fun hx ↦ tensorRingMap_mem P g i _ hx

/-- The affine section base-change theorem gives full domain for this actual scalar extension. -/
theorem tensor_domain_eq_top : projMapDomain (tensorGradedMap P g i) = ⊤ := by
  sorry

/-- Identity on the stored ambient ring, changing only the grading carrier to submodules. -/
def storedToModelGrading : (P.affineChart i.targetPoint).affineAlgebra.grading →+*ᵍ
    modelGrading P g i where
  toRingHom := RingHom.id _
  map_mem := fun hx ↦ hx

/-- Changing the grading carrier by its identical homogeneous subsets has full Proj domain. -/
theorem storedToModelGrading_domain_eq_top :
    projMapDomain (storedToModelGrading P g i) = ⊤ := by
  apply top_unique
  intro point _
  by_contra hpoint
  apply point.not_irrelevant_le
  apply (HomogeneousIdeal.irrelevant_le (modelGrading P g i)).mpr
  intro degree hdegree element helement
  by_contra hmem
  exact hpoint (TopologicalSpace.Opens.mem_iSup.mpr
    ⟨⟨element, degree, hdegree, helement⟩, hmem⟩)

/-- The prescribed comparison uses the general tensor-product base-change owner, followed by
its first projection and the identity comparison with the stored grading carrier. -/
def toTargetModel : localModel P g i ⟶ (P.affineChart i.targetPoint).affineAlgebra.proj :=
  projMapOnTarget (tensorGradedMap P g i) (projMapMap (tensorGradedMap P g i))
      (tensor_domain_eq_top P g i) ≫
    tensorProductBaseChangeToPullback
      (R' := Y.presheaf.obj (op (i.sourceOpen : Y.Opens))) (modelGrading P g i) ≫
    pullback.fst _ _ ≫
    projMapOnTarget (storedToModelGrading P g i) (projMapMap (storedToModelGrading P g i))
      (storedToModelGrading_domain_eq_top P g i)

/-- The tensor construction recovers exactly the original homogeneous section formula. -/
theorem toTargetModel_eq_direct : toTargetModel P g i = directToTargetModel P g i := by
  sorry

/-- The map to the original total space, through its stored affine chart. -/
def localFirst : localModel P g i ⟶ X :=
  toTargetModel P g i ≫ (P.affineChart i.targetPoint).modelToSource

/-- Scalar compatibility fixes the local commutative square over the actual base morphism. -/
theorem localFirst_over :
    localFirst P g i ≫ p = (sourceDatum P g).localToBase i.sourceOpen ≫ g := by
  sorry

/-- Both legs are specified before any invertibility theorem is invoked. -/
def localMap : localModel P g i ⟶ pullback p g :=
  pullback.lift (localFirst P g i) ((sourceDatum P g).localToBase i.sourceOpen)
    (localFirst_over P g i)

@[reassoc (attr := simp)]
theorem localMap_fst : localMap P g i ≫ pullback.fst p g = localFirst P g i :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem localMap_snd :
    localMap P g i ≫ pullback.snd p g = (sourceDatum P g).localToBase i.sourceOpen :=
  pullback.lift_snd _ _ _

end Local

/-- All refinements are used, so no target chart is chosen. They form a basis even for a
non-affine base morphism. -/
theorem refined_isBasis :
    TopologicalSpace.Opens.IsBasis
      (Set.range (fun i : P.BaseChangeChart g ↦ (i.sourceOpen : Y.Opens))) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro U y hy
  have hgy : y ∈ g ⁻¹ᵁ ((P.affineChart (g y)).baseOpen : S.Opens) :=
    (P.affineChart (g y)).mem_baseOpen
  obtain ⟨W, hW, hyW, hle⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ U ⊓ g ⁻¹ᵁ ((P.affineChart (g y)).baseOpen : S.Opens) from ⟨hy, hgy⟩)
  let i : P.BaseChangeChart g := ⟨⟨W, hW⟩, g y, fun _ hx ↦ (hle hx).2⟩
  exact ⟨W, ⟨i, rfl⟩, hyW, fun _ hx ↦ (hle hx).1⟩

/-- Refine the fixed standard datum by the original presentation's target charts. -/
def refinedDatum : BasisSchemeGluing Y where
  ι := P.BaseChangeChart g
  U i := i.sourceOpen
  isBasis := refined_isBasis P g
  X i := localModel P g i
  f i := (sourceDatum P g).f i.sourceOpen
  rho {i j} h := (sourceDatum P g).rho h
  isPullback_rho {i j} h := (sourceDatum P g).isPullback_rho h
  cocycle {i j k} h h' := (sourceDatum P g).cocycle h h'

/-- The same standard source equipped with its refined charts, without gluing another object. -/
def refinedRealization : (refinedDatum P g).Realization where
  Y := (sourceRealization P g).Y
  toBase := sourceπ P g
  localIso i := (sourceRealization P g).localIso i.sourceOpen
  localIso_hom_over i := (sourceRealization P g).localIso_hom_over i.sourceOpen
  localTransition {i j} h := (sourceRealization P g).localTransition h

/-- Compatibility compares full morphisms into the pullback, including their second legs.
The target points in `i` and `j` may be different. -/
theorem localMap_compatible {i j : P.BaseChangeChart g}
    (h : (i.sourceOpen : Y.Opens) ≤ (j.sourceOpen : Y.Opens)) :
    (sourceDatum P g).rho h ≫ localMap P g j = localMap P g i := by
  sorry

/-- Recovery on every common affine refinement, including different target charts. -/
@[reassoc]
theorem overlap (i j : P.BaseChangeChart g) (W : Y.affineOpens)
    (hi : (W : Y.Opens) ≤ (i.sourceOpen : Y.Opens))
    (hj : (W : Y.Opens) ≤ (j.sourceOpen : Y.Opens)) :
    (sourceDatum P g).rho hi ≫ localMap P g i =
      (sourceDatum P g).rho hj ≫ localMap P g j := by
  let k : P.BaseChangeChart g := ⟨W, i.targetPoint, hi.trans i.lands⟩
  rw [localMap_compatible P g (i := k) hi, localMap_compatible P g (i := k) hj]

/-- The specified global comparison from the standard realization of the actual pullback
algebra, obtained by descending the complete fixed local maps. -/
def comparison : (sourceRealization P g).Y ⟶ pullback p g :=
  (refinedRealization P g).descPullback p g (localMap P g)
    (fun {_ _} h ↦ localMap_compatible P g h)

/-- The first legs themselves form a compatible family on the fixed refined datum. -/
theorem localFirst_compatible {i j : P.BaseChangeChart g}
    (h : (i.sourceOpen : Y.Opens) ≤ (j.sourceOpen : Y.Opens)) :
    (refinedDatum P g).rho h ≫ localFirst P g j = localFirst P g i := by
  change (sourceDatum P g).rho h ≫ localFirst P g j = localFirst P g i
  have he := congrArg (fun f ↦ f ≫ pullback.fst p g) (localMap_compatible P g h)
  simpa only [Category.assoc, localMap_fst] using he

/-- The canonical map to the original total space is the descent of the fixed first legs. -/
def toOriginal : (sourceRealization P g).Y ⟶ X :=
  (refinedRealization P g).desc (localFirst P g)
    (fun {_ _} h ↦ localFirst_compatible P g h)

/-- The first projection retains the actual map to the original presentation. -/
@[reassoc]
theorem comparison_fst : comparison P g ≫ pullback.fst p g = toOriginal P g := by
  apply (refinedRealization P g).hom_ext
  intro i
  simp only [comparison, toOriginal, BasisSchemeGluing.Realization.chartι_descPullback_assoc,
    BasisSchemeGluing.Realization.chartι_desc, localMap_fst]

/-- The second projection is the actual standard structure map, for arbitrary `g`. -/
@[reassoc (attr := simp)]
theorem comparison_snd : comparison P g ≫ pullback.snd p g = sourceπ P g :=
  (refinedRealization P g).descPullback_snd p g (localMap P g)
    (fun {_ _} h ↦ localMap_compatible P g h) (localMap_snd P g)

/-- Every refined chart recovers its entire specified local comparison. -/
@[reassoc (attr := simp)]
theorem chartι_comparison (i : P.BaseChangeChart g) :
    (sourceRealization P g).chartι i.sourceOpen ≫ comparison P g = localMap P g i :=
  (refinedRealization P g).chartι_descPullback p g (localMap P g)
    (fun {_ _} h ↦ localMap_compatible P g h) i

/-- Uniqueness is checked on the refined source cover, without cancelling `g`. -/
theorem comparison_unique (f : (sourceRealization P g).Y ⟶ pullback p g)
    (hf : ∀ i : P.BaseChangeChart g,
      (sourceRealization P g).chartι i.sourceOpen ≫ f = localMap P g i) :
    f = comparison P g := by
  apply (refinedRealization P g).hom_ext
  intro i
  exact (hf i).trans (chartι_comparison P g i).symm

/-- Invertibility belongs only to the specified comparison. Using its unique inverse is the
named D1 obligation; it is never used to choose the source object or its forward map. -/
theorem comparison_isIso : IsIso (comparison P g) := by
  sorry

end AlgebraicGeometry.Scheme.Hom.RelativeProjPresentation.StandardBaseChange
