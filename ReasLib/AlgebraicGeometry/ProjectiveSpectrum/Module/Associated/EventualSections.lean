module

public import ReasLib.Algebra.Module.Graded.Shift.NatInt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.ShiftedSections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.TwistedSections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Associated
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.ShiftComparison
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.DegreeOneCover
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GradedSections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.DegreeOpen
public import ReasLib.RingTheory.GradedAlgebra.GeneratedBy
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Eventual sections of associated module sheaves

This module constructs the canonical maps from the homogeneous pieces of an internally graded
module to the global sections of the corresponding tensor twists of its associated sheaf.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry DirectSum TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Proj.AssociatedModule.ShiftedSections

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (ℳ : ℤ → Submodule ℤ M) [SetLike.GradedSMul 𝒜 ℳ]

/-- The degree-`n` piece is the degree-zero piece of the grading shifted by `n`. -/
@[stacks 0B5R "degree as the zero piece of a shifted grading"]
theorem degree_eq_shift_zero (ℳ : ℤ → Submodule ℤ M) (n : ℤ) :
    ℳ n = GradedModule.shiftGrading ℳ n 0 := by
  simp [GradedModule.shiftGrading]

/-- View a homogeneous element as a degree-zero element of the translated grading, without
changing its underlying module element. -/
def toShiftZero (n : ℤ) : ℳ n →+ GradedModule.shiftGrading ℳ n 0 where
  toFun m := ⟨m, by rw [← degree_eq_shift_zero ℳ n]; exact m.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The canonical section of the translated associated sheaf, given at each point by `m/1`. -/
@[stacks 0AG2 "canonical section of a shifted associated module"]
noncomputable def sectionMap (n : ℤ) : ℳ n →+ degree 𝒜 ℳ n :=
  (degreeZeroToGlobalSections 𝒜 (GradedModule.shiftGrading ℳ n)).toAddMonoidHom.comp
    (toShiftZero ℳ n)

/-- Evaluation of the canonical section is the homogeneous fraction with denominator one. -/
@[simp]
theorem sectionMap_atPoint (n : ℤ) (m : ℳ n) (x : (⊤ : (Proj 𝒜).Opens)) :
    (((sectionMap 𝒜 ℳ n m).1 x).1 :
      LocalizedModule x.1.asHomogeneousIdeal.toIdeal.primeCompl M) =
        LocalizedModule.mk (m : M) (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl) := rfl

/-- On a positive-degree standard open, the canonical shifted section is the fraction `m/1`.
The numerator is regarded as degree zero in the translated grading. -/
theorem sectionMap_away {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (n : ℤ) (m : ℳ n) :
    restrict 𝒜 (GradedModule.shiftGrading ℳ n) le_top (sectionMap 𝒜 ℳ n m) =
      awaySection 𝒜 (GradedModule.shiftGrading ℳ n) f hd
        ⟨LocalizedModule.mk (m : M) (1 : Submonoid.powers (f : A)),
          HomogeneousLocalization.Module.mk_mem_degreeZeroPart 𝒜
            (nonnegativeGrading (GradedModule.shiftGrading ℳ n))
            (Submonoid.powers (f : A)) (toShiftZero ℳ n m)
            (1 : 𝒜 0) (by simp)⟩ :=
  degreeZeroToGlobalSections_away 𝒜 (GradedModule.shiftGrading ℳ n) f hd
    (toShiftZero ℳ n m)

/-- The sheaves associated to all translated module gradings, equipped with the canonical maps
from the corresponding homogeneous pieces to global sections. -/
@[stacks 0B5R "presentation of shifted associated sheaves"]
noncomputable def presentation :
    Proj.AssociatedModule.Presentation 𝒜 (fun n : ℤ ↦ (ℳ n : Type u)) :=
  Proj.AssociatedModule.Presentation.ofFamily
    (fun n : ℤ ↦ sheaf 𝒜 (GradedModule.shiftGrading ℳ n))
    (sectionMap 𝒜 ℳ)

/-- The canonical presentation uses exactly the associated sheaf of the translated grading. -/
@[simp]
theorem presentation_associatedTwist (n : ℤ) :
    (presentation 𝒜 ℳ).associatedTwist n =
      sheaf 𝒜 (GradedModule.shiftGrading ℳ n) := rfl

/-- The canonical presentation uses the explicit fraction section map. -/
@[simp]
theorem presentation_sectionMap (n : ℤ) :
    (presentation 𝒜 ℳ).sectionMap n = sectionMap 𝒜 ℳ n := rfl

-- Expose the existing canonical action through the presentation projection locally. No second
-- choice of homogeneous action is registered for arbitrary presentations.
local instance presentationGmodule [DirectSum.Decomposition ℳ] :
    DirectSum.Gmodule (fun d : ℕ ↦ 𝒜 d)
      (fun n : ℤ ↦ Γ((presentation 𝒜 ℳ).associatedTwist n, ⊤)) :=
  instGmodule 𝒜 ℳ

/-- The actual fraction maps respect the canonical homogeneous action on shifted sections. -/
@[stacks 01MR "the canonical shifted-section presentation is graded"]
theorem presentation_isGraded [DirectSum.Decomposition ℳ] :
    (presentation 𝒜 ℳ).IsGraded := by
  intro d n a m
  apply Subtype.ext
  funext z
  apply Subtype.ext
  change LocalizedModule.mk ((a : A) • (m : M)) _ =
    LocalizedModule.map _ (LinearMap.lsmul A M (a : A))
      (LocalizedModule.mk (m : M) _)
  rw [LocalizedModule.map_mk]
  rfl

/-- The canonical graded map to shifted associated-sheaf sections. Both actions are induced by
the given graded module and homogeneous multiplication; no presentation or action is supplied
by the caller. -/
@[stacks 01MR "canonical graded associated-module section map"]
noncomputable def gradedMap [DirectSum.Decomposition ℳ] :
    (⨁ n : ℤ, ℳ n) →ₗ[(⨁ d : ℕ, 𝒜 d)] (⨁ n : ℤ, degree 𝒜 ℳ n) :=
  Presentation.gradedMap (fun n : ℤ ↦ (ℳ n : Type u))
    (presentation 𝒜 ℳ) (presentation_isGraded 𝒜 ℳ)

/-- On a homogeneous summand the canonical graded map is the fraction section in that degree. -/
@[simp]
theorem gradedMap_of [DirectSum.Decomposition ℳ] (n : ℤ) (m : ℳ n) :
    gradedMap 𝒜 ℳ (DirectSum.of (fun i : ℤ ↦ (ℳ i : Type u)) n m) =
      DirectSum.of (degree 𝒜 ℳ) n (sectionMap 𝒜 ℳ n m) :=
  Presentation.gradedMap_of (fun i : ℤ ↦ (ℳ i : Type u))
    (presentation 𝒜 ℳ) (presentation_isGraded 𝒜 ℳ) n m

/-- The actual tensor twist `M̃ ⊗ 𝒪(n)`, constructed by sheafifying the pointwise tensor
product. This uses the existing module-sheafification tensor owner. -/
abbrev tensorTwistSheaf (n : ℤ) : (Proj 𝒜).Modules :=
  ModuleSheafification.tensorObj (Proj 𝒜).sheaf
    (sheaf 𝒜 ℳ).val (twistingSheaf 𝒜 n).val

/-- The bilinear universal property identifies `tensorTwistSheaf` as the tensor product of the
actual associated sheaf and the actual twisting sheaf. Both directions are explicit maps. -/
def tensorTwistSheafHomEquiv (n : ℤ) (H : (Proj 𝒜).Modules) :
    (tensorTwistSheaf 𝒜 ℳ n ⟶ H) ≃
      PresheafOfModules.BilinearMap (Proj 𝒜).sheaf.obj
        (sheaf 𝒜 ℳ).val (twistingSheaf 𝒜 n).val H.val :=
  (ModuleSheafification.tensorHomEquiv (Proj 𝒜).sheaf H).trans
    (PresheafOfModules.BilinearMap.homEquiv
      (R := (Proj 𝒜).sheaf.obj) (F := (sheaf 𝒜 ℳ).val)
      (G := (twistingSheaf 𝒜 n).val) (H := H.val)).symm

/-- The pure tensor section given directly by the sheafification unit. -/
def tensorPureSection (n : ℤ) (U : ((Proj 𝒜).Opens)ᵒᵖ)
    (s : (sheaf 𝒜 ℳ).val.obj U) (t : (twistingSheaf 𝒜 n).val.obj U) :
    (tensorTwistSheaf 𝒜 ℳ n).val.obj U :=
  (ModuleSheafification.tensorUnitToVal (Proj 𝒜).sheaf
    (sheaf 𝒜 ℳ).val (twistingSheaf 𝒜 n).val).app U (s ⊗ₜ t)

set_option backward.isDefEq.respectTransparency false in
private theorem tensorPureSection_map (n : ℤ) {U V : ((Proj 𝒜).Opens)ᵒᵖ} (i : U ⟶ V)
    (s : (sheaf 𝒜 ℳ).val.obj U) (t : (twistingSheaf 𝒜 n).val.obj U) :
    (tensorTwistSheaf 𝒜 ℳ n).val.map i (tensorPureSection 𝒜 ℳ n U s t) =
      tensorPureSection 𝒜 ℳ n V
        ((sheaf 𝒜 ℳ).val.map i s) ((twistingSheaf 𝒜 n).val.map i t) := by
  let η := ModuleSheafification.tensorUnitToVal (Proj 𝒜).sheaf
    (sheaf 𝒜 ℳ).val (twistingSheaf 𝒜 n).val
  exact (PresheafOfModules.naturality_apply η i _).symm.trans
    (congrArg (η.app V) (PresheafOfModules.Monoidal.tensorObj_map_tmul i s t))

private theorem tensorFraction_liftOfLE {S T : Submonoid A} (h : S ≤ T) (m : M) (s : S) :
    LocalizedModule.liftOfLE S T h (LocalizedModule.mk m s) =
      LocalizedModule.mk m ⟨s.1, h s.2⟩ := by
  simpa only [← IsLocalizedModule.mk_eq_mk'] using
    IsLocalizedModule.liftOfLE_mk' S T h
      (LocalizedModule.mkLinearMap S M) (LocalizedModule.mkLinearMap T M) m s

set_option backward.isDefEq.respectTransparency false in
private theorem tensorSection_smul_apply (U : (Proj 𝒜).Opens)
    (r : (Proj 𝒜).presheaf.obj (op U)) (s : sections 𝒜 ℳ U) (x : U) :
    (((r • s).1 x).1 : LocalizedModule x.1.asHomogeneousIdeal.toIdeal.primeCompl M) =
      (r.1 x).val • (s.1 x).1 := by
  change ((Proj.stalkIso 𝒜 x.1).hom.hom
    (((Proj 𝒜).presheaf.germ U x.1 x.2).hom r)).val • (s.1 x).1 = _
  exact congrArg (fun z : HomogeneousLocalization 𝒜
    x.1.asHomogeneousIdeal.toIdeal.primeCompl ↦ z.val • (s.1 x).1)
      (Proj.stalkIso'_germ 𝒜 U x.1 x.2 r)

/-- Global sections of the actual tensor twist. -/
abbrev tensorDegree (n : ℤ) : Type u := Γ(tensorTwistSheaf 𝒜 ℳ n, ⊤)

/-- Homogeneous multiplication on the twisting factor, followed by pointwise tensoring and
sheafification, gives the canonical action between tensor twists. -/
def tensorActionMap {d : ℕ} (a : 𝒜 d) (n : ℤ) :
    tensorTwistSheaf 𝒜 ℳ n ⟶ tensorTwistSheaf 𝒜 ℳ ((d : ℤ) + n) :=
  ModuleSheafification.tensorMap (Proj 𝒜).sheaf
    (𝟙 (sheaf 𝒜 ℳ).val) (Proj.TwistedSections.twistMap 𝒜 a n).val

/-- The canonical homogeneous action on sections of the sheafified tensor twists. -/
def tensorSmul {d : ℕ} {n : ℤ} (a : 𝒜 d) (s : tensorDegree 𝒜 ℳ n) :
    tensorDegree 𝒜 ℳ ((d : ℤ) + n) :=
  (Scheme.Modules.globalSectionsMap (tensorActionMap 𝒜 ℳ a n)).hom s

set_option backward.isDefEq.respectTransparency false in
/-- With the first factor fixed, the tensor map is the map of the tensor functor. -/
private theorem tensorMap_id_left
    (P : PresheafOfModules ((Proj 𝒜).sheaf.obj ⋙ forget₂ CommRingCat RingCat))
    {Q Q' : PresheafOfModules ((Proj 𝒜).sheaf.obj ⋙ forget₂ CommRingCat RingCat)}
    (g : Q ⟶ Q') :
    ModuleSheafification.tensorMap (Proj 𝒜).sheaf (𝟙 P) g =
      ((ModuleSheafification.tensorFunctor (Proj 𝒜).sheaf).obj P).map g := by
  unfold ModuleSheafification.tensorMap
  let T := ModuleSheafification.tensorFunctor (Proj 𝒜).sheaf
  have h := congrArg (fun η : T.obj P ⟶ T.obj P ↦
    η.app Q ≫ (T.obj P).map g) (T.map_id P)
  exact h.trans (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
private theorem tensorActionMap_pure {d : ℕ} (a : 𝒜 d) (n : ℤ)
    (U : ((Proj 𝒜).Opens)ᵒᵖ)
    (s : (sheaf 𝒜 ℳ).val.obj U) (t : (twistingSheaf 𝒜 n).val.obj U) :
    ((tensorActionMap 𝒜 ℳ a n).val.app U).hom
      (tensorPureSection 𝒜 ℳ n U s t) =
      tensorPureSection 𝒜 ℳ ((d : ℤ) + n) U s
        (((Proj.TwistedSections.twistMap 𝒜 a n).val.app U).hom t) := by
  let S := moduleSheafification (Proj 𝒜).sheaf
  let P := (sheaf 𝒜 ℳ).val
  let T := (CategoryTheory.MonoidalCategory.curriedTensor
    (PresheafOfModules ((Proj 𝒜).sheaf.obj ⋙ forget₂ CommRingCat RingCat))).obj P
  let g := (Proj.TwistedSections.twistMap 𝒜 a n).val
  let η := moduleSheafificationUnit (Proj 𝒜).sheaf ≫
    Functor.whiskerLeft S (ValRestriction.natTransInv (Proj 𝒜).sheaf)
  have h := η.naturality (T.map g)
  simp only [η, NatTrans.comp_app, Functor.whiskerLeft_app, ValRestriction.natTransInv_app] at h
  have hmap : tensorActionMap 𝒜 ℳ a n = S.map (T.map g) := by
    unfold tensorActionMap
    rw [tensorMap_id_left]
    rfl
  have h' : ModuleSheafification.tensorUnitToVal (Proj 𝒜).sheaf _ _ ≫
      (tensorActionMap 𝒜 ℳ a n).val =
        T.map g ≫ ModuleSheafification.tensorUnitToVal (Proj 𝒜).sheaf _ _ := by
    rw [hmap]
    exact h.symm
  have hh := congrArg (fun z ↦ (z.app U).hom (s ⊗ₜ t)) h'
  change ((tensorActionMap 𝒜 ℳ a n).val.app U).hom
      (tensorPureSection 𝒜 ℳ n U s t) =
    tensorPureSection 𝒜 ℳ ((d : ℤ) + n) U s
      (((Proj.TwistedSections.twistMap 𝒜 a n).val.app U).hom t) at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
/-- Tensoring and sheafifying is additive in the second presheaf. -/
private theorem tensorFunctor_additive :
    ((ModuleSheafification.tensorFunctor (Proj 𝒜).sheaf).obj
      (sheaf 𝒜 ℳ).val).Additive := by
  let T := (ModuleSheafification.tensorFunctor (Proj 𝒜).sheaf).obj
    (Proj.AssociatedModule.sheaf 𝒜 ℳ).val
  change T.Additive
  letI : (moduleSheafification (Proj 𝒜).sheaf).IsLeftAdjoint :=
    (moduleSheafificationAdjunction (Proj 𝒜).sheaf).isLeftAdjoint
  letI : Limits.PreservesColimitsOfSize.{u, u}
      (MonoidalCategory.tensorLeft (Proj.AssociatedModule.sheaf 𝒜 ℳ).val) :=
    inferInstanceAs (Limits.PreservesColimitsOfSize.{u, u}
      (MonoidalCategory.tensorLeft
        (show PresheafOfModules.{u} ((Proj 𝒜).sheaf.obj ⋙
          forget₂ CommRingCat RingCat) from (Proj.AssociatedModule.sheaf 𝒜 ℳ).val)))
  letI : Limits.PreservesColimitsOfSize.{u, u} T := by
    change Limits.PreservesColimitsOfSize.{u, u}
      (MonoidalCategory.tensorLeft (Proj.AssociatedModule.sheaf 𝒜 ℳ).val ⋙
        moduleSheafification (Proj 𝒜).sheaf)
    infer_instance
  letI := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts T
  exact Functor.additive_of_preservesBinaryBiproducts T

set_option backward.isDefEq.respectTransparency false in
/-- The tensor action is additive in homogeneous scalars. -/
private theorem tensorSmul_add_scalar {m : ℕ} {n : ℤ} (p q : 𝒜 m)
    (x : tensorDegree 𝒜 ℳ n) :
    tensorSmul 𝒜 ℳ (p + q) x = tensorSmul 𝒜 ℳ p x + tensorSmul 𝒜 ℳ q x := by
  have ht : Proj.TwistedSections.twistMap 𝒜 (p + q) n = Proj.TwistedSections.twistMap 𝒜 p n + Proj.TwistedSections.twistMap 𝒜 q n := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x
    apply Subtype.ext
    change LocalizedModule.map _ (LinearMap.mulLeft A (p.1 + q.1)) (s.1 x).1 =
      LocalizedModule.map _ (LinearMap.mulLeft A p.1) (s.1 x).1 +
        LocalizedModule.map _ (LinearMap.mulLeft A q.1) (s.1 x).1
    have hm : LinearMap.mulLeft A (p.1 + q.1) =
        LinearMap.mulLeft A p.1 + LinearMap.mulLeft A q.1 := by
      apply LinearMap.ext
      intro a
      exact add_mul _ _ _
    rw [hm]
    exact congrArg (fun h ↦ h (s.1 x).1)
      ((IsLocalizedModule.map x.1.asHomogeneousIdeal.toIdeal.primeCompl
        (LocalizedModule.mkLinearMap x.1.asHomogeneousIdeal.toIdeal.primeCompl A)
        (LocalizedModule.mkLinearMap x.1.asHomogeneousIdeal.toIdeal.primeCompl A)).map_add
          (LinearMap.mulLeft A p.1) (LinearMap.mulLeft A q.1))
  let T := (ModuleSheafification.tensorFunctor (Proj 𝒜).sheaf).obj (sheaf 𝒜 ℳ).val
  letI : T.Additive := tensorFunctor_additive 𝒜 ℳ
  have ha : tensorActionMap 𝒜 ℳ (p + q) n =
      tensorActionMap 𝒜 ℳ p n + tensorActionMap 𝒜 ℳ q n := by
    calc
      _ = T.map (Proj.TwistedSections.twistMap 𝒜 (p + q) n).val :=
        tensorMap_id_left 𝒜 (sheaf 𝒜 ℳ).val _
      _ = T.map ((Proj.TwistedSections.twistMap 𝒜 p n).val +
          (Proj.TwistedSections.twistMap 𝒜 q n).val) :=
        congrArg (fun f : twistingSheaf 𝒜 n ⟶ twistingSheaf 𝒜 ((m : ℤ) + n) ↦
          T.map f.val) ht
      _ = T.map (Proj.TwistedSections.twistMap 𝒜 p n).val +
          T.map (Proj.TwistedSections.twistMap 𝒜 q n).val := T.map_add
      _ = _ := congrArg₂ (fun f g ↦ f + g)
        (tensorMap_id_left 𝒜 (sheaf 𝒜 ℳ).val
          (Proj.TwistedSections.twistMap 𝒜 p n).val).symm
        (tensorMap_id_left 𝒜 (sheaf 𝒜 ℳ).val
          (Proj.TwistedSections.twistMap 𝒜 q n).val).symm
  exact congrArg (fun f : tensorTwistSheaf 𝒜 ℳ n ⟶
    tensorTwistSheaf 𝒜 ℳ ((m : ℤ) + n) ↦ (Scheme.Modules.globalSectionsMap f).hom x) ha

set_option backward.isDefEq.respectTransparency false in
/-- The zero homogeneous scalar acts by zero on tensor sections. -/
private theorem tensorSmul_zero_scalar {m : ℕ} {n : ℤ}
    (x : tensorDegree 𝒜 ℳ n) : tensorSmul 𝒜 ℳ (0 : 𝒜 m) x = 0 := by
  have ht : Proj.TwistedSections.twistMap 𝒜 (0 : 𝒜 m) n = 0 := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x
    apply Subtype.ext
    change LocalizedModule.map _ (LinearMap.mulLeft A (0 : A)) (s.1 x).1 = 0
    have hm : LinearMap.mulLeft A (0 : A) = 0 := by
      apply LinearMap.ext
      intro a
      exact zero_mul a
    rw [hm]
    exact congrArg (fun h ↦ h (s.1 x).1)
      ((IsLocalizedModule.map x.1.asHomogeneousIdeal.toIdeal.primeCompl
        (LocalizedModule.mkLinearMap x.1.asHomogeneousIdeal.toIdeal.primeCompl A)
        (LocalizedModule.mkLinearMap x.1.asHomogeneousIdeal.toIdeal.primeCompl A)).map_zero)
  let T := (ModuleSheafification.tensorFunctor (Proj 𝒜).sheaf).obj (sheaf 𝒜 ℳ).val
  letI : T.Additive := tensorFunctor_additive 𝒜 ℳ
  have ha : tensorActionMap 𝒜 ℳ (0 : 𝒜 m) n = 0 := by
    calc
      _ = T.map (Proj.TwistedSections.twistMap 𝒜 (0 : 𝒜 m) n).val :=
        tensorMap_id_left 𝒜 (sheaf 𝒜 ℳ).val _
      _ = T.map 0 :=
        congrArg (fun f : twistingSheaf 𝒜 n ⟶ twistingSheaf 𝒜 ((m : ℤ) + n) ↦
          T.map f.val) ht
      _ = 0 := T.map_zero _ _
  exact congrArg (fun f : tensorTwistSheaf 𝒜 ℳ n ⟶
    tensorTwistSheaf 𝒜 ℳ ((m : ℤ) + n) ↦ (Scheme.Modules.globalSectionsMap f).hom x) ha

set_option backward.isDefEq.respectTransparency false in
/-- The explicit tensor action defines the canonical graded module on tensor-twist sections. -/
instance instTensorGmodule :
    DirectSum.Gmodule (fun d : ℕ ↦ 𝒜 d) (tensorDegree 𝒜 ℳ) where
  smul := fun a s ↦ tensorSmul 𝒜 ℳ a s
  one_smul := by
    intro x
    let F := sheaf 𝒜 ℳ
    rcases x with ⟨n, x⟩
    have hid (h : ∀ i : ℤ, Set.MapsTo (LinearMap.mulLeft A (1 : A))
        (GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n i)
        (GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n i)) :
        AssociatedModule.map (𝒜 := 𝒜)
          (ℳ := GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n)
          (ℵ := GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n)
          (φ := LinearMap.mulLeft A (1 : A)) (hφ := h) =
        𝟙 (AssociatedModule.twistingSheaf (R := ℤ) (A := A) 𝒜 n) := by
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro U
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      apply Subtype.ext
      funext y
      apply Subtype.ext
      change LocalizedModule.map _ (LinearMap.mulLeft A (1 : A)) (s.1 y).1 = (s.1 y).1
      have hm : LinearMap.mulLeft A (1 : A) = LinearMap.id := by
        apply LinearMap.ext
        intro a
        exact one_mul a
      rw [hm]
      simp
    have hunit (k : ℤ) (hk : k = n)
        (h : ∀ i : ℤ, Set.MapsTo (LinearMap.mulLeft A (1 : A))
          (GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n i)
          (GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) k i)) :
        HEq ((Scheme.Modules.globalSectionsMap
          (ModuleSheafification.tensorMap (Proj 𝒜).sheaf (𝟙 F.val) (AssociatedModule.map (𝒜 := 𝒜)
            (ℳ := GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n)
            (ℵ := GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) k)
            (φ := LinearMap.mulLeft A (1 : A)) (hφ := h)).val)).hom x) x := by
      subst k
      rw [hid]
      change HEq (((ModuleSheafification.tensorMap (Proj 𝒜).sheaf (𝟙 F.val) (𝟙 (AssociatedModule.twistingSheaf (R := ℤ) (A := A) 𝒜 n).val)).val.app
        (Opposite.op ⊤)).hom x) x
      have ht := (tensorMap_id_left 𝒜 F.val
        (𝟙 (twistingSheaf 𝒜 n).val)).trans
          (((ModuleSheafification.tensorFunctor (Proj 𝒜).sheaf).obj F.val).map_id
            (twistingSheaf 𝒜 n).val)
      erw [ht]
      rfl
    apply Sigma.ext (show (0 : ℕ) +ᵥ n = n from zero_add n)
    exact hunit _ (zero_add n) (Proj.TwistedSections.mulMapsTo 𝒜 (1 : 𝒜 0) n)
  mul_smul := by
    intro a b x
    let F := sheaf 𝒜 ℳ
    rcases a with ⟨i, p⟩
    rcases b with ⟨j, q⟩
    rcases x with ⟨n, x⟩
    let ℳ₀ := GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n
    let ℵ := GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) ((j : ℤ) + n)
    let ℘ := GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜)
      ((i : ℤ) + ((j : ℤ) + n))
    have hcomp
        (hq : ∀ k : ℤ, Set.MapsTo (LinearMap.mulLeft A q.1) (ℳ₀ k) (ℵ k))
        (hp : ∀ k : ℤ, Set.MapsTo (LinearMap.mulLeft A p.1) (ℵ k) (℘ k))
        (hpq : ∀ k : ℤ, Set.MapsTo (LinearMap.mulLeft A (p.1 * q.1)) (ℳ₀ k) (℘ k)) :
        AssociatedModule.map (𝒜 := 𝒜) (ℳ := ℳ₀) (ℵ := ℘)
          (φ := LinearMap.mulLeft A (p.1 * q.1)) (hφ := hpq) =
        AssociatedModule.map (𝒜 := 𝒜) (ℳ := ℳ₀) (ℵ := ℵ)
          (φ := LinearMap.mulLeft A q.1) (hφ := hq) ≫
        AssociatedModule.map (𝒜 := 𝒜) (ℳ := ℵ) (ℵ := ℘)
          (φ := LinearMap.mulLeft A p.1) (hφ := hp) := by
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro U
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      apply Subtype.ext
      funext y
      apply Subtype.ext
      change LocalizedModule.map _ (LinearMap.mulLeft A (p.1 * q.1)) (s.1 y).1 =
        LocalizedModule.map _ (LinearMap.mulLeft A p.1)
          (LocalizedModule.map _ (LinearMap.mulLeft A q.1) (s.1 y).1)
      have hm : LinearMap.mulLeft A (p.1 * q.1) =
          (LinearMap.mulLeft A p.1).comp (LinearMap.mulLeft A q.1) := by
        apply LinearMap.ext
        intro a
        exact mul_assoc _ _ _
      rw [hm]
      exact congrArg
        (fun h : LocalizedModule _ A →ₗ[A] LocalizedModule _ A ↦ h (s.1 y).1)
        (IsLocalizedModule.map_comp' _ (LocalizedModule.mkLinearMap _ A)
          (LocalizedModule.mkLinearMap _ A) (LocalizedModule.mkLinearMap _ A)
          (LinearMap.mulLeft A q.1) (LinearMap.mulLeft A p.1))
    have haction (k : ℤ) (hk : k = (i : ℤ) + ((j : ℤ) + n))
        (h : ∀ l : ℤ, Set.MapsTo (LinearMap.mulLeft A (p.1 * q.1)) (ℳ₀ l)
          (GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) k l)) :
        HEq ((Scheme.Modules.globalSectionsMap
          (ModuleSheafification.tensorMap (Proj 𝒜).sheaf (𝟙 F.val) (AssociatedModule.map (𝒜 := 𝒜) (ℳ := ℳ₀)
            (ℵ := GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) k)
            (φ := LinearMap.mulLeft A (p.1 * q.1)) (hφ := h)).val)).hom x)
          (tensorSmul 𝒜 ℳ p (tensorSmul 𝒜 ℳ q x)) := by
      subst k
      rw [hcomp (Proj.TwistedSections.mulMapsTo 𝒜 q n) (Proj.TwistedSections.mulMapsTo 𝒜 p ((j : ℤ) + n)) h]
      change HEq ((Scheme.Modules.globalSectionsMap
        (ModuleSheafification.tensorMap (Proj 𝒜).sheaf (𝟙 F.val) ((Proj.TwistedSections.twistMap 𝒜 q n ≫ Proj.TwistedSections.twistMap 𝒜 p ((j : ℤ) + n))).val)).hom x)
        (tensorSmul 𝒜 ℳ p (tensorSmul 𝒜 ℳ q x))
      let g := (Proj.TwistedSections.twistMap 𝒜 q n).val
      let g' := (Proj.TwistedSections.twistMap 𝒜 p ((j : ℤ) + n)).val
      let T := (ModuleSheafification.tensorFunctor (Proj 𝒜).sheaf).obj F.val
      have hc : ModuleSheafification.tensorMap (Proj 𝒜).sheaf (𝟙 F.val) (g ≫ g') =
          ModuleSheafification.tensorMap (Proj 𝒜).sheaf (𝟙 F.val) g ≫
            ModuleSheafification.tensorMap (Proj 𝒜).sheaf (𝟙 F.val) g' := by
        calc
          _ = T.map (g ≫ g') := tensorMap_id_left 𝒜 F.val (g ≫ g')
          _ = T.map g ≫ T.map g' := T.map_comp g g'
          _ = _ := congrArg₂ (fun f g ↦ f ≫ g)
            (tensorMap_id_left 𝒜 F.val g).symm (tensorMap_id_left 𝒜 F.val g').symm
      erw [hc]
      rfl
    have hindex : ((i + j : ℕ) : ℤ) + n = (i : ℤ) + ((j : ℤ) + n) := by
      rw [Nat.cast_add, add_assoc]
    apply Sigma.ext hindex
    exact haction _ hindex
      (Proj.TwistedSections.mulMapsTo 𝒜 (⟨p.1 * q.1, SetLike.mul_mem_graded p.2 q.2⟩ : 𝒜 (i + j)) n)
  smul_add := fun a s t ↦
    _root_.map_add (Scheme.Modules.globalSectionsMap (tensorActionMap 𝒜 ℳ a _)).hom s t
  smul_zero := fun a ↦
    _root_.map_zero (Scheme.Modules.globalSectionsMap (tensorActionMap 𝒜 ℳ a _)).hom
  add_smul := by exact tensorSmul_add_scalar 𝒜 ℳ
  zero_smul := by exact tensorSmul_zero_scalar 𝒜 ℳ

/-- The canonical comparison from the actual tensor twist to the shifted associated sheaf.
It descends the explicit localized tensor pairing, then applies the tensor right-unit map. -/
def tensorShiftComparison [DirectSum.Decomposition ℳ] (n : ℤ) :
    tensorTwistSheaf 𝒜 ℳ n ⟶ sheaf 𝒜 (GradedModule.shiftGrading ℳ n) :=
  ModuleSheafification.tensorLift (Proj 𝒜).sheaf
      (sheaf 𝒜 (GradedModule.TensorProduct.grading A ℳ
        (GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n)))
      (Proj.AssociatedModule.Tensor.bilinear 𝒜 ℳ
        (GradedModule.shiftGrading
          (DirectSum.Decomposition.natToIntGrading 𝒜) n)).toHom ≫
    map 𝒜
      (GradedModule.TensorProduct.gradingFor A 𝒜 ℳ
        (GradedModule.shiftGrading
          (DirectSum.Decomposition.natToIntGrading 𝒜) n))
      (GradedModule.shiftGrading ℳ n) (TensorProduct.rid A M).toLinearMap
      (ShiftComparison.tensorRid_mapsTo 𝒜 ℳ n)

set_option backward.isDefEq.respectTransparency false in
/-- On pure sections the comparison is the localized tensor pairing followed by the ordinary
module right-unit map, fixing the canonical meaning of the shift comparison. -/
theorem tensorShiftComparison_pure [DirectSum.Decomposition ℳ]
    (n : ℤ) (U : ((Proj 𝒜).Opens)ᵒᵖ)
    (s : (sheaf 𝒜 ℳ).val.obj U) (t : (twistingSheaf 𝒜 n).val.obj U) :
    ((tensorShiftComparison 𝒜 ℳ n).val.app U).hom (tensorPureSection 𝒜 ℳ n U s t) =
      mapSection 𝒜
        (GradedModule.TensorProduct.gradingFor A 𝒜 ℳ
          (GradedModule.shiftGrading
            (DirectSum.Decomposition.natToIntGrading 𝒜) n))
        (GradedModule.shiftGrading ℳ n) (TensorProduct.rid A M).toLinearMap
        (ShiftComparison.tensorRid_mapsTo 𝒜 ℳ n) U.unop
        (Proj.AssociatedModule.Tensor.sectionValue 𝒜 ℳ
          (GradedModule.shiftGrading
            (DirectSum.Decomposition.natToIntGrading 𝒜) n) U.unop s t) := by
  let b := Proj.AssociatedModule.Tensor.bilinear 𝒜 ℳ
    (GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n)
  have h : ModuleSheafification.tensorUnitToVal (Proj 𝒜).sheaf
        (sheaf 𝒜 ℳ).val (twistingSheaf 𝒜 n).val ≫
      (ModuleSheafification.tensorLift (Proj 𝒜).sheaf _ b.toHom).val = b.toHom := by
    change moduleSheafificationUnitToVal (Proj 𝒜).sheaf _ ≫ _ = _
    rw [← moduleSheafificationHomEquiv_apply
      (J := Opens.grothendieckTopology (Proj 𝒜)) (Proj 𝒜).sheaf]
    exact (ModuleSheafification.tensorHomEquiv (Proj 𝒜).sheaf _).apply_symm_apply b.toHom
  have ht := congrArg (fun k ↦ (k.app U).hom (s ⊗ₜ t)) h
  change ((map 𝒜
    (GradedModule.TensorProduct.gradingFor A 𝒜 ℳ
      (GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n))
    (GradedModule.shiftGrading ℳ n) (TensorProduct.rid A M).toLinearMap
    (ShiftComparison.tensorRid_mapsTo 𝒜 ℳ n)).val.app U).hom
    (((ModuleSheafification.tensorLift (Proj 𝒜).sheaf _ b.toHom).val.app U).hom
      (tensorPureSection 𝒜 ℳ n U s t)) = _
  rw [show ((ModuleSheafification.tensorLift (Proj 𝒜).sheaf _ b.toHom).val.app U).hom
      (tensorPureSection 𝒜 ℳ n U s t) = (b.toHom.app U).hom (s ⊗ₜ t) from ht]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The monoidal tensor presentation and the sheafified pointwise tensor give the same
comparison under the canonical, independently constructed tensor isomorphism. -/
private theorem tensorShiftComparison_monoidal [DirectSum.Decomposition ℳ] (n : ℤ) :
    ShiftComparison.canonicalHom 𝒜 ℳ n =
      (ModuleSheafification.tensorObjIso (Proj 𝒜).sheaf
        (sheaf 𝒜 ℳ) (twistingSheaf 𝒜 n)).hom ≫ tensorShiftComparison 𝒜 ℳ n := by
  simp only [ShiftComparison.canonicalHom, Tensor.hom, SectionBilinearMap.hom,
    BilinearMap.hom, BilinearMap.homEquiv, Equiv.trans_apply]
  rfl

/-- Under the degree-one standard-open cover the canonical shift comparison is an isomorphism.
This property is not used to extract any of the section-map data below. -/
theorem tensorShiftComparison_isIso [DirectSum.Decomposition ℳ]
    (hcover : Proj.degreeOpen 𝒜 1 = ⊤) (n : ℤ) :
    IsIso (tensorShiftComparison 𝒜 ℳ n) := by
  have h := ShiftComparison.isIso_of_degreeOpen_one_eq_top 𝒜 ℳ
    (ShiftComparison.canonical 𝒜 ℳ) hcover n
  change IsIso (ShiftComparison.canonicalHom 𝒜 ℳ n) at h
  rw [tensorShiftComparison_monoidal] at h
  exact (isIso_comp_left_iff
    (ModuleSheafification.tensorObjIso (Proj 𝒜).sheaf
      (sheaf 𝒜 ℳ) (twistingSheaf 𝒜 n)).hom (tensorShiftComparison 𝒜 ℳ n)).mp h

/-- On `D₊(f)`, the fraction `f^((-n).toNat) m / f^(n.toNat)` has degree zero. -/
theorem tensorModuleFraction_mem (n : ℤ) (f : 𝒜 1) (m : ℳ n) :
    LocalizedModule.mk ((f : A) ^ (-n).toNat • (m : M))
        (⟨(f : A) ^ n.toNat, ⟨n.toNat, rfl⟩⟩ : Submonoid.powers (f : A)) ∈
      away 𝒜 ℳ f := by
  refine HomogeneousLocalization.Module.mk_mem_degreeZeroPart 𝒜
    (nonnegativeGrading ℳ) (Submonoid.powers (f : A))
    (i := n.toNat) ⟨_, ?_⟩
    ⟨(f : A) ^ n.toNat, by simpa using SetLike.pow_mem_graded n.toNat f.property⟩
    ⟨n.toNat, rfl⟩
  have hf : (f : A) ^ (-n).toNat ∈ 𝒜 ((-n).toNat * 1) :=
    SetLike.pow_mem_graded _ f.property
  have hm := SetLike.GradedSMul.smul_mem (A := 𝒜) (B := ℳ) hf m.property
  change _ ∈ ℳ (n.toNat : ℤ)
  have he : ((-n).toNat * 1) +ᵥ n = (n.toNat : ℤ) := by
    change (((-n).toNat * 1 : ℕ) : ℤ) + n = _
    simp only [mul_one]
    omega
  exact he ▸ hm

/-- The explicit degree-zero fraction `m/f^n`, also for negative `n`. -/
def tensorModuleFraction (n : ℤ) (f : 𝒜 1) (m : ℳ n) : away 𝒜 ℳ f :=
  ⟨LocalizedModule.mk ((f : A) ^ (-n).toNat • (m : M))
      (⟨(f : A) ^ n.toNat, ⟨n.toNat, rfl⟩⟩ : Submonoid.powers (f : A)),
    tensorModuleFraction_mem 𝒜 ℳ n f m⟩

/-- The fraction `f^(n.toNat)/f^((-n).toNat)` has degree zero in the shifted regular grading. -/
theorem tensorTwistFraction_mem (n : ℤ) (f : 𝒜 1) :
    LocalizedModule.mk ((f : A) ^ n.toNat)
        (⟨(f : A) ^ (-n).toNat, ⟨(-n).toNat, rfl⟩⟩ : Submonoid.powers (f : A)) ∈
      away 𝒜 (GradedModule.shiftGrading
        (DirectSum.Decomposition.natToIntGrading 𝒜) n) f := by
  refine HomogeneousLocalization.Module.mk_mem_degreeZeroPart 𝒜
    (nonnegativeGrading (GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading 𝒜) n))
    (Submonoid.powers (f : A)) (i := (-n).toNat) ⟨_, ?_⟩
    ⟨(f : A) ^ (-n).toNat,
      by simpa using SetLike.pow_mem_graded (-n).toNat f.property⟩
    ⟨(-n).toNat, rfl⟩
  have hf : (f : A) ^ n.toNat ∈ 𝒜 (n.toNat * 1) :=
    SetLike.pow_mem_graded _ f.property
  simpa only [nonnegativeGrading, GradedModule.shiftGrading,
    Equiv.addRight_symm_apply, neg_neg, smul_eq_mul, mul_one,
    show (0 : ℤ) ≤ ((-n).toNat : ℤ) + n by omega,
    DirectSum.Decomposition.natToIntGrading, if_true,
    show (((-n).toNat : ℤ) + n).toNat = n.toNat by omega] using hf

/-- The explicit local generator `f^n` of `𝒪(n)` on a degree-one standard open. -/
def tensorTwistFraction (n : ℤ) (f : 𝒜 1) :
    away 𝒜 (GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading 𝒜) n) f :=
  ⟨LocalizedModule.mk ((f : A) ^ n.toNat)
      (⟨(f : A) ^ (-n).toNat, ⟨(-n).toNat, rfl⟩⟩ : Submonoid.powers (f : A)),
    tensorTwistFraction_mem 𝒜 n f⟩

set_option backward.isDefEq.respectTransparency false in
/-- The local tensor section `(m/f^n) ⊗ f^n` on `D₊(f)`. -/
def tensorSectionOnBasicOpen (n : ℤ) (f : 𝒜 1) :
    ℳ n →+ Γ(tensorTwistSheaf 𝒜 ℳ n, Proj.basicOpen 𝒜 (f : A)) where
  toFun m := tensorPureSection 𝒜 ℳ n (op (Proj.basicOpen 𝒜 (f : A)))
    (awaySection 𝒜 ℳ f (by decide) (tensorModuleFraction 𝒜 ℳ n f m))
    (awaySection 𝒜 (GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading 𝒜) n) f (by decide)
      (tensorTwistFraction 𝒜 n f))
  map_zero' := by
    have hm : tensorModuleFraction 𝒜 ℳ n f 0 = 0 := by
      apply Subtype.ext
      change LocalizedModule.mk ((f : A) ^ (-n).toNat • (0 : M)) _ = 0
      rw [_root_.smul_zero, LocalizedModule.zero_mk]
    have hz : awaySection 𝒜 ℳ f (by decide) 0 = 0 := by
      apply Subtype.ext
      funext x
      apply Subtype.ext
      exact _root_.map_zero (LocalizedModule.liftOfLE (Submonoid.powers (f : A))
        x.1.asHomogeneousIdeal.toIdeal.primeCompl (Submonoid.powers_le.mpr x.2))
    unfold tensorPureSection
    rw [hm, hz, TensorProduct.zero_tmul, _root_.map_zero]
  map_add' := by
    intro m m'
    have hm : tensorModuleFraction 𝒜 ℳ n f (m + m') =
        tensorModuleFraction 𝒜 ℳ n f m + tensorModuleFraction 𝒜 ℳ n f m' := by
      apply Subtype.ext
      simp only [Submodule.coe_add]
      change LocalizedModule.mk ((f : A) ^ (-n).toNat • ((m : M) + (m' : M))) _ =
        LocalizedModule.mk ((f : A) ^ (-n).toNat • (m : M)) _ +
          LocalizedModule.mk ((f : A) ^ (-n).toNat • (m' : M)) _
      rw [_root_.smul_add]
      simpa only [← IsLocalizedModule.mk_eq_mk'] using
        (IsLocalizedModule.mk'_add
          (LocalizedModule.mkLinearMap (Submonoid.powers (f : A)) M)
          ((f : A) ^ (-n).toNat • (m : M))
          ((f : A) ^ (-n).toNat • (m' : M))
          (⟨(f : A) ^ n.toNat, ⟨n.toNat, rfl⟩⟩ : Submonoid.powers (f : A)))
    unfold tensorPureSection
    rw [hm, awaySection_add, TensorProduct.add_tmul, _root_.map_add]

/-- Inclusion of a degree-one standard open into `Proj`. -/
abbrev tensorSectionCoverι (f : 𝒜 1) :
    Proj.basicOpen 𝒜 (f : A) ⟶ (⊤ : (Proj 𝒜).Opens) := homOfLE le_top

/-- The degree-one covering assumption supplies exactly the cover used for tensor sections. -/
theorem tensorSectionCover_mem (hcover : Proj.degreeOpen 𝒜 1 = ⊤) :
    Sieve.ofArrows (fun f : 𝒜 1 ↦ Proj.basicOpen 𝒜 (f : A))
        (tensorSectionCoverι 𝒜) ∈
      Opens.grothendieckTopology (Proj 𝒜) (⊤ : (Proj 𝒜).Opens) := by
  intro x hx
  have hx' : x ∈ Proj.degreeOpen 𝒜 1 := by simpa only [hcover] using hx
  obtain ⟨f, hf⟩ := Opens.mem_iSup.mp hx'
  obtain ⟨hf, hxf⟩ := Opens.mem_iSup.mp hf
  exact ⟨Proj.basicOpen 𝒜 f, homOfLE le_top,
    Sieve.ofArrows_mk _ _ (⟨f, hf⟩ : 𝒜 1), hxf⟩

set_option backward.isDefEq.respectTransparency false in
/-- The explicit local tensor maps agree on every overlap. -/
theorem tensorSectionOnBasicOpen_compatible (n : ℤ) (m : ℳ n)
    {W : (Proj 𝒜).Opens} {f g : 𝒜 1}
    (a : W ⟶ Proj.basicOpen 𝒜 (f : A)) (b : W ⟶ Proj.basicOpen 𝒜 (g : A))
    (hab : a ≫ tensorSectionCoverι 𝒜 f = b ≫ tensorSectionCoverι 𝒜 g) :
    (tensorTwistSheaf 𝒜 ℳ n).val.presheaf.map a.op
        (tensorSectionOnBasicOpen 𝒜 ℳ n f m) =
      (tensorTwistSheaf 𝒜 ℳ n).val.presheaf.map b.op
        (tensorSectionOnBasicOpen 𝒜 ℳ n g m) := by
  let r₁ : HomogeneousLocalization.Away 𝒜 (f : A) :=
    HomogeneousLocalization.Away.mk 𝒜 f.2 n.toNat ((g : A) ^ n.toNat)
      (by simpa using SetLike.pow_mem_graded n.toNat g.2)
  let r₂ : HomogeneousLocalization.Away 𝒜 (g : A) :=
    HomogeneousLocalization.Away.mk 𝒜 g.2 (-n).toNat ((f : A) ^ (-n).toNat)
      (by simpa using SetLike.pow_mem_graded (-n).toNat f.2)
  let r : (Proj 𝒜).presheaf.obj (op W) :=
    (Proj 𝒜).presheaf.map a.op ((Proj.awayToSection 𝒜 (f : A)) r₁) *
      (Proj 𝒜).presheaf.map b.op ((Proj.awayToSection 𝒜 (g : A)) r₂)
  have hr (x : W) :
      (r.1 x).val = Localization.mk ((g : A) ^ n.toNat * (f : A) ^ (-n).toNat)
        (⟨(f : A) ^ n.toNat, (Submonoid.powers_le.mpr (a.le x.2)) ⟨n.toNat, rfl⟩⟩ *
          ⟨(g : A) ^ (-n).toNat,
            (Submonoid.powers_le.mpr (b.le x.2)) ⟨(-n).toNat, rfl⟩⟩) := by
    change (HomogeneousLocalization.mapId 𝒜 _ r₁ *
      HomogeneousLocalization.mapId 𝒜 _ r₂).val = _
    simp only [r₁, r₂, HomogeneousLocalization.Away.mk,
      HomogeneousLocalization.mapId, HomogeneousLocalization.map_mk,
      HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mul, Localization.mk_mul]
    rfl
  let sf := (sheaf 𝒜 ℳ).val.map a.op
    (awaySection 𝒜 ℳ f (by decide) (tensorModuleFraction 𝒜 ℳ n f m))
  let sg := (sheaf 𝒜 ℳ).val.map b.op
    (awaySection 𝒜 ℳ g (by decide) (tensorModuleFraction 𝒜 ℳ n g m))
  let tf := (twistingSheaf 𝒜 n).val.map a.op
    (awaySection 𝒜 (GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading 𝒜) n) f (by decide)
      (tensorTwistFraction 𝒜 n f))
  let tg := (twistingSheaf 𝒜 n).val.map b.op
    (awaySection 𝒜 (GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading 𝒜) n) g (by decide)
      (tensorTwistFraction 𝒜 n g))
  have hs : sf = r • sg := by
    apply Subtype.ext
    funext x
    apply Subtype.ext
    rw [tensorSection_smul_apply, hr]
    change LocalizedModule.liftOfLE _ _ _
      (LocalizedModule.mk ((f : A) ^ (-n).toNat • (m : M)) _) =
        Localization.mk _ _ • LocalizedModule.liftOfLE _ _ _
          (LocalizedModule.mk ((g : A) ^ (-n).toNat • (m : M)) _)
    rw [tensorFraction_liftOfLE, tensorFraction_liftOfLE, LocalizedModule.mk_smul_mk]
    apply LocalizedModule.mk_eq.mpr
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, Submonoid.coe_mul,
      _root_.one_smul, smul_smul]
    congr 1
    ring
  have ht : tg = r • tf := by
    apply Subtype.ext
    funext x
    apply Subtype.ext
    rw [tensorSection_smul_apply, hr]
    change LocalizedModule.liftOfLE _ _ _
      (LocalizedModule.mk ((g : A) ^ n.toNat) _) =
        Localization.mk _ _ • LocalizedModule.liftOfLE _ _ _
          (LocalizedModule.mk ((f : A) ^ n.toNat) _)
    rw [tensorFraction_liftOfLE, tensorFraction_liftOfLE, LocalizedModule.mk_smul_mk]
    apply LocalizedModule.mk_eq.mpr
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, Submonoid.coe_mul,
      _root_.one_smul, smul_eq_mul]
    ring
  change (tensorTwistSheaf 𝒜 ℳ n).val.map a.op
    (tensorPureSection 𝒜 ℳ n _ _ _) =
      (tensorTwistSheaf 𝒜 ℳ n).val.map b.op (tensorPureSection 𝒜 ℳ n _ _ _)
  rw [tensorPureSection_map, tensorPureSection_map]
  change tensorPureSection 𝒜 ℳ n (op W) sf tf =
    tensorPureSection 𝒜 ℳ n (op W) sg tg
  rw [hs, ht]
  unfold tensorPureSection
  congr 1
  exact TensorProduct.smul_tmul (R := (Proj 𝒜).presheaf.obj (op W)) r sg tf

/-- The degree-one cover as a cover of the opens site. -/
def tensorSectionCover (hcover : Proj.degreeOpen 𝒜 1 = ⊤) :
    (Opens.grothendieckTopology (Proj 𝒜)).Cover (⊤ : (Proj 𝒜).Opens) :=
  ⟨_, tensorSectionCover_mem 𝒜 hcover⟩

/-- The specified local tensor sections as a concrete matching family. A sieve arrow is
represented by a factorization through a degree-one standard open; the factorization is
supplied by the proved sieve-membership API. The compatibility field is a property of this
explicit family, not an existence assertion used to choose a global section. -/
def tensorSectionMatchingFamily (hcover : Proj.degreeOpen 𝒜 1 = ⊤)
    (n : ℤ) (m : ℳ n) :
    Meq (tensorTwistSheaf 𝒜 ℳ n).val.presheaf (tensorSectionCover 𝒜 hcover) := by
  let chart : (tensorSectionCover 𝒜 hcover).Arrow → 𝒜 1 := fun I ↦
    Sieve.ofArrows.i (Y := fun f : 𝒜 1 ↦ Proj.basicOpen 𝒜 (f : A))
      (f := tensorSectionCoverι 𝒜) I.hf
  let chartMap (I : (tensorSectionCover 𝒜 hcover).Arrow) :
      I.Y ⟶ Proj.basicOpen 𝒜 (chart I : A) :=
    Sieve.ofArrows.h (Y := fun f : 𝒜 1 ↦ Proj.basicOpen 𝒜 (f : A))
      (f := tensorSectionCoverι 𝒜) I.hf
  have hfac (I : (tensorSectionCover 𝒜 hcover).Arrow) :
      chartMap I ≫ tensorSectionCoverι 𝒜 (chart I) = I.f :=
    Sieve.ofArrows.fac I.hf
  refine ⟨fun I ↦ (tensorTwistSheaf 𝒜 ℳ n).val.presheaf.map (chartMap I).op
    (tensorSectionOnBasicOpen 𝒜 ℳ n (chart I) m), ?_⟩
  intro I
  have hab :
      (I.r.g₁ ≫ chartMap I.fst) ≫ tensorSectionCoverι 𝒜 (chart I.fst) =
        (I.r.g₂ ≫ chartMap I.snd) ≫ tensorSectionCoverι 𝒜 (chart I.snd) := by
    simpa only [Category.assoc, hfac] using I.r.w
  simpa only [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply] using
    (tensorSectionOnBasicOpen_compatible 𝒜 ℳ n m
      (I.r.g₁ ≫ chartMap I.fst) (I.r.g₂ ≫ chartMap I.snd) hab)

/-- Any factorization of a sieve arrow through a degree-one standard open computes the same
matching-family value. In particular the value is independent of the selected chart. -/
theorem tensorSectionMatchingFamily_apply (hcover : Proj.degreeOpen 𝒜 1 = ⊤)
    (n : ℤ) (m : ℳ n) (I : (tensorSectionCover 𝒜 hcover).Arrow) (f : 𝒜 1)
    (a : I.Y ⟶ Proj.basicOpen 𝒜 (f : A))
    (ha : a ≫ tensorSectionCoverι 𝒜 f = I.f) :
    tensorSectionMatchingFamily 𝒜 ℳ hcover n m I =
      (tensorTwistSheaf 𝒜 ℳ n).val.presheaf.map a.op
        (tensorSectionOnBasicOpen 𝒜 ℳ n f m) := by
  let cf : 𝒜 1 := Sieve.ofArrows.i
    (Y := fun g : 𝒜 1 ↦ Proj.basicOpen 𝒜 (g : A)) (f := tensorSectionCoverι 𝒜) I.hf
  let ca : I.Y ⟶ Proj.basicOpen 𝒜 (cf : A) := Sieve.ofArrows.h
    (Y := fun g : 𝒜 1 ↦ Proj.basicOpen 𝒜 (g : A)) (f := tensorSectionCoverι 𝒜) I.hf
  have hfac : ca ≫ tensorSectionCoverι 𝒜 cf = I.f := Sieve.ofArrows.fac I.hf
  change (tensorTwistSheaf 𝒜 ℳ n).val.presheaf.map ca.op
    (tensorSectionOnBasicOpen 𝒜 ℳ n cf m) = _
  exact tensorSectionOnBasicOpen_compatible 𝒜 ℳ n m ca a (hfac.trans ha.symm)

/-- Matching-family values commute with every restriction of sieve arrows. -/
theorem tensorSectionMatchingFamily_restrict (hcover : Proj.degreeOpen 𝒜 1 = ⊤)
    (n : ℤ) (m : ℳ n) (I : (tensorSectionCover 𝒜 hcover).Arrow)
    {W : (Proj 𝒜).Opens} (a : W ⟶ I.Y) :
    (tensorTwistSheaf 𝒜 ℳ n).val.presheaf.map a.op
        (tensorSectionMatchingFamily 𝒜 ℳ hcover n m I) =
      tensorSectionMatchingFamily 𝒜 ℳ hcover n m (I.precomp a) := by
  have h := ((tensorSectionMatchingFamily 𝒜 ℳ hcover n m).condition
    (GrothendieckTopology.Cover.Relation.mk' (I.precompRelation a))).symm
  change (tensorTwistSheaf 𝒜 ℳ n).val.presheaf.map a.op
      (tensorSectionMatchingFamily 𝒜 ℳ hcover n m I) =
    (tensorTwistSheaf 𝒜 ℳ n).val.presheaf.map (𝟙 W).op
      (tensorSectionMatchingFamily 𝒜 ℳ hcover n m (I.precomp a)) at h
  rw [op_id, (tensorTwistSheaf 𝒜 ℳ n).val.presheaf.map_id (op W)] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The plus lift of the explicit matching family recovers its value on each covering chart. -/
private theorem tensorSectionMatchingFamily_glue_basicOpen
    (hcover : Proj.degreeOpen 𝒜 1 = ⊤) (n : ℤ) (m : ℳ n) (f : 𝒜 1) :
    (tensorTwistSheaf 𝒜 ℳ n).val.presheaf.map (tensorSectionCoverι 𝒜 f).op
      (((Opens.grothendieckTopology (Proj 𝒜)).plusLift
        (𝟙 (tensorTwistSheaf 𝒜 ℳ n).val.presheaf)
        (tensorTwistSheaf 𝒜 ℳ n).isSheaf).app (op ⊤)
        (GrothendieckTopology.Plus.mk (tensorSectionMatchingFamily 𝒜 ℳ hcover n m))) =
      tensorSectionOnBasicOpen 𝒜 ℳ n f m := by
  let J := Opens.grothendieckTopology (Proj 𝒜)
  let F := (tensorTwistSheaf 𝒜 ℳ n).val.presheaf
  let x := tensorSectionMatchingFamily 𝒜 ℳ hcover n m
  let L := J.plusLift (𝟙 F) (tensorTwistSheaf 𝒜 ℳ n).isSheaf
  let I : (tensorSectionCover 𝒜 hcover).Arrow :=
    { Y := Proj.basicOpen 𝒜 (f : A)
      f := tensorSectionCoverι 𝒜 f
      hf := Sieve.ofArrows_mk _ _ f }
  have hres : F.map I.f.op (L.app (op ⊤) (GrothendieckTopology.Plus.mk x)) = x I := by
    calc
      _ = L.app (op I.Y) ((J.plusObj F).map I.f.op
          (GrothendieckTopology.Plus.mk x)) :=
        (CategoryTheory.congr_fun (L.naturality I.f.op) _).symm
      _ = L.app (op I.Y) ((J.toPlus F).app (op I.Y) (x I)) := by
        rw [GrothendieckTopology.Plus.toPlus_apply]
      _ = x I := CategoryTheory.congr_fun
        (NatTrans.congr_app (J.toPlus_plusLift (𝟙 F)
          (tensorTwistSheaf 𝒜 ℳ n).isSheaf) (op I.Y)) (x I)
  exact hres.trans (by
    simpa [x, I, AddMonoidHom.id_apply] using
      tensorSectionMatchingFamily_apply 𝒜 ℳ hcover n m I f (𝟙 _) (by simp [I]))

set_option backward.isDefEq.respectTransparency false in
/-- Stacks `0AG3`: the explicit matching family gives a section of the plus construction by
the multiequalizer and colimit maps. The canonical plus lift of the actual tensor sheaf then
gives its global section. No global section is selected from an admitted existence theorem. -/
@[stacks 0AG3 "canonical map to actual tensor-twist sections"]
def tensorSectionMap (hcover : Proj.degreeOpen 𝒜 1 = ⊤) (n : ℤ) :
    ℳ n →+ Γ(tensorTwistSheaf 𝒜 ℳ n, ⊤) where
  toFun m := ((Opens.grothendieckTopology (Proj 𝒜)).plusLift
      (𝟙 (tensorTwistSheaf 𝒜 ℳ n).val.presheaf)
      (tensorTwistSheaf 𝒜 ℳ n).isSheaf).app (op ⊤)
    (GrothendieckTopology.Plus.mk (tensorSectionMatchingFamily 𝒜 ℳ hcover n m))
  map_zero' := by
    apply TopCat.Sheaf.eq_of_locally_eq'
      (⟨(tensorTwistSheaf 𝒜 ℳ n).val.presheaf,
        (tensorTwistSheaf 𝒜 ℳ n).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (Proj 𝒜))
      (fun f : 𝒜 1 ↦ Proj.basicOpen 𝒜 (f : A)) ⊤ (tensorSectionCoverι 𝒜)
      (by
        rw [← hcover]
        exact iSup₂_le fun f hf ↦ le_iSup (fun f : 𝒜 1 ↦ Proj.basicOpen 𝒜 (f : A)) ⟨f, hf⟩)
    intro f
    rw [tensorSectionMatchingFamily_glue_basicOpen, _root_.map_zero, _root_.map_zero]
  map_add' := by
    intro m m'
    apply TopCat.Sheaf.eq_of_locally_eq'
      (⟨(tensorTwistSheaf 𝒜 ℳ n).val.presheaf,
        (tensorTwistSheaf 𝒜 ℳ n).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (Proj 𝒜))
      (fun f : 𝒜 1 ↦ Proj.basicOpen 𝒜 (f : A)) ⊤ (tensorSectionCoverι 𝒜)
      (by
        rw [← hcover]
        exact iSup₂_le fun f hf ↦ le_iSup (fun f : 𝒜 1 ↦ Proj.basicOpen 𝒜 (f : A)) ⟨f, hf⟩)
    intro f
    rw [_root_.map_add, tensorSectionMatchingFamily_glue_basicOpen,
      tensorSectionMatchingFamily_glue_basicOpen,
      tensorSectionMatchingFamily_glue_basicOpen, _root_.map_add]

/-- The glued map restricts to `(m/f^n) ⊗ f^n` on every degree-one standard open. -/
theorem tensorSectionMap_basicOpen (hcover : Proj.degreeOpen 𝒜 1 = ⊤)
    (n : ℤ) (f : 𝒜 1) (m : ℳ n) :
    (tensorTwistSheaf 𝒜 ℳ n).val.map (tensorSectionCoverι 𝒜 f).op
        (tensorSectionMap 𝒜 ℳ hcover n m) =
      tensorSectionOnBasicOpen 𝒜 ℳ n f m :=
  tensorSectionMatchingFamily_glue_basicOpen 𝒜 ℳ hcover n m f

/-- The actual canonical shift comparison sends the tensor section to the original `m/1`
section. This identifies the glued construction with transport through the comparison. -/
theorem tensorSectionMap_comparison [DirectSum.Decomposition ℳ]
    (hcover : Proj.degreeOpen 𝒜 1 = ⊤) (n : ℤ) (m : ℳ n) :
    (Scheme.Modules.globalSectionsMap (tensorShiftComparison 𝒜 ℳ n)).hom
        (tensorSectionMap 𝒜 ℳ hcover n m) = sectionMap 𝒜 ℳ n m := by
  apply TopCat.Sheaf.eq_of_locally_eq'
    (⟨(sheaf 𝒜 (GradedModule.shiftGrading ℳ n)).val.presheaf,
      (sheaf 𝒜 (GradedModule.shiftGrading ℳ n)).isSheaf⟩ :
      TopCat.Sheaf AddCommGrpCat (Proj 𝒜))
    (fun f : 𝒜 1 ↦ Proj.basicOpen 𝒜 (f : A)) ⊤ (tensorSectionCoverι 𝒜)
    (by
      rw [← hcover]
      exact iSup₂_le fun f hf ↦ le_iSup
        (fun f : 𝒜 1 ↦ Proj.basicOpen 𝒜 (f : A)) ⟨f, hf⟩)
  intro f
  change (sheaf 𝒜 (GradedModule.shiftGrading ℳ n)).val.map
    (tensorSectionCoverι 𝒜 f).op
    (((tensorShiftComparison 𝒜 ℳ n).val.app (op ⊤)).hom
      (tensorSectionMap 𝒜 ℳ hcover n m)) = _
  rw [← PresheafOfModules.naturality_apply,
    tensorSectionMap_basicOpen]
  change ((tensorShiftComparison 𝒜 ℳ n).val.app _).hom
    (tensorPureSection 𝒜 ℳ n _ _ _) = _
  rw [tensorShiftComparison_pure]
  apply Subtype.ext
  funext x
  apply Subtype.ext
  change LocalizedModule.map _ (TensorProduct.rid A M).toLinearMap
    (LocalizedModule.tensorProductLinearEquiv _
      (LocalizedModule.liftOfLE _ _ _ (tensorModuleFraction 𝒜 ℳ n f m).1 ⊗ₜ
        LocalizedModule.liftOfLE _ _ _ (tensorTwistFraction 𝒜 n f).1)) =
      LocalizedModule.mk (m : M) 1
  simp only [tensorModuleFraction, tensorTwistFraction,
    IsLocalizedModule.mk_eq_mk', IsLocalizedModule.liftOfLE_mk']
  simp only [← IsLocalizedModule.mk_eq_mk',
    LocalizedModule.tensorProductLinearEquiv_apply_mk_tmul_mk,
    LocalizedModule.map_mk]
  apply LocalizedModule.mk_eq.mpr
  refine ⟨1, ?_⟩
  simp only [Submonoid.smul_def, Submonoid.coe_mul, _root_.one_smul]
  change (f : A) ^ n.toNat • ((f : A) ^ (-n).toNat • (m : M)) =
    ((f : A) ^ n.toNat * (f : A) ^ (-n).toNat) • (m : M)
  exact smul_smul _ _ _

/-- The tensor section is the unique preimage of `m/1` under the canonical comparison. -/
theorem tensorSectionMap_unique [DirectSum.Decomposition ℳ]
    (hcover : Proj.degreeOpen 𝒜 1 = ⊤) (n : ℤ) (m : ℳ n)
    (s : Γ(tensorTwistSheaf 𝒜 ℳ n, ⊤))
    (hs : (Scheme.Modules.globalSectionsMap (tensorShiftComparison 𝒜 ℳ n)).hom s =
      sectionMap 𝒜 ℳ n m) : s = tensorSectionMap 𝒜 ℳ hcover n m := by
  letI := tensorShiftComparison_isIso 𝒜 ℳ hcover n
  apply (ConcreteCategory.bijective_of_isIso
    ((tensorShiftComparison 𝒜 ℳ n).app ⊤)).injective
  exact hs.trans (tensorSectionMap_comparison 𝒜 ℳ hcover n m).symm

/-- The canonical presentation of the actual tensor twists under the degree-one cover. -/
def tensorPresentation (hcover : Proj.degreeOpen 𝒜 1 = ⊤) :
    Presentation 𝒜 (fun n : ℤ ↦ (ℳ n : Type u)) :=
  Presentation.ofFamily (tensorTwistSheaf 𝒜 ℳ) (tensorSectionMap 𝒜 ℳ hcover)

/-- The tensor presentation has the actual sheafified tensor product in each degree. -/
@[simp]
theorem tensorPresentation_associatedTwist (hcover : Proj.degreeOpen 𝒜 1 = ⊤) (n : ℤ) :
    (tensorPresentation 𝒜 ℳ hcover).associatedTwist n = tensorTwistSheaf 𝒜 ℳ n := rfl

/-- The tensor presentation uses the specified local tensor sections and their gluing. -/
@[simp]
theorem tensorPresentation_sectionMap (hcover : Proj.degreeOpen 𝒜 1 = ⊤) (n : ℤ) :
    (tensorPresentation 𝒜 ℳ hcover).sectionMap n = tensorSectionMap 𝒜 ℳ hcover n := rfl

local instance tensorPresentationGmodule (hcover : Proj.degreeOpen 𝒜 1 = ⊤) :
    DirectSum.Gmodule (fun d : ℕ ↦ 𝒜 d)
      (fun n : ℤ ↦ Γ((tensorPresentation 𝒜 ℳ hcover).associatedTwist n, ⊤)) :=
  instTensorGmodule 𝒜 ℳ

set_option backward.isDefEq.respectTransparency false in
private theorem tensorSectionOnBasicOpen_smul {d : ℕ} (a : 𝒜 d) (n : ℤ) (m : ℳ n) (f : 𝒜 1) :
    tensorSectionOnBasicOpen 𝒜 ℳ ((d : ℤ) + n) f
        (GradedMonoid.GSMul.smul (A := fun e : ℕ ↦ 𝒜 e)
          (M := fun i : ℤ ↦ (ℳ i : Type u)) a m) =
      ((tensorActionMap 𝒜 ℳ a n).val.app (op (Proj.basicOpen 𝒜 (f : A)))).hom
        (tensorSectionOnBasicOpen 𝒜 ℳ n f m) := by
  let k : ℤ := (d : ℤ) + n
  let r₀ : HomogeneousLocalization.Away 𝒜 (f : A) :=
    HomogeneousLocalization.Away.mk 𝒜 f.2 d (a : A) (by simpa using a.2)
  let r : (Proj 𝒜).presheaf.obj (op (Proj.basicOpen 𝒜 (f : A))) :=
    Proj.awayToSection 𝒜 (f : A) r₀
  have hr (x : Proj.basicOpen 𝒜 (f : A)) : (r.1 x).val =
      Localization.mk (a : A)
        ⟨(f : A) ^ d, (Submonoid.powers_le.mpr x.2) ⟨d, rfl⟩⟩ := by
    change (HomogeneousLocalization.mapId 𝒜 _ r₀).val = _
    simp only [r₀, HomogeneousLocalization.Away.mk,
      HomogeneousLocalization.mapId, HomogeneousLocalization.map_mk,
      HomogeneousLocalization.val_mk]
    rfl
  have hp : (f : A) ^ k.toNat * (f : A) ^ (-n).toNat =
      (f : A) ^ d * (f : A) ^ (-k).toNat * (f : A) ^ n.toNat := by
    have he : k.toNat + (-n).toNat = d + (-k).toNat + n.toNat := by
      dsimp [k]
      omega
    simp only [← pow_add, he]
  let s : (sheaf 𝒜 ℳ).val.obj (op (Proj.basicOpen 𝒜 (f : A))) := awaySection 𝒜 ℳ f (by decide) (tensorModuleFraction 𝒜 ℳ n f m)
  let s' : (sheaf 𝒜 ℳ).val.obj (op (Proj.basicOpen 𝒜 (f : A))) := awaySection 𝒜 ℳ f (by decide) (tensorModuleFraction 𝒜 ℳ k f
    (GradedMonoid.GSMul.smul (A := fun e : ℕ ↦ 𝒜 e)
      (M := fun i : ℤ ↦ (ℳ i : Type u)) a m))
  let t : (twistingSheaf 𝒜 n).val.obj (op (Proj.basicOpen 𝒜 (f : A))) := awaySection 𝒜 (GradedModule.shiftGrading
    (DirectSum.Decomposition.natToIntGrading 𝒜) n) f (by decide)
    (tensorTwistFraction 𝒜 n f)
  let t' : (twistingSheaf 𝒜 k).val.obj (op (Proj.basicOpen 𝒜 (f : A))) := awaySection 𝒜 (GradedModule.shiftGrading
    (DirectSum.Decomposition.natToIntGrading 𝒜) k) f (by decide)
    (tensorTwistFraction 𝒜 k f)
  have hs : s' = r • s := by
    apply Subtype.ext
    funext x
    apply Subtype.ext
    rw [tensorSection_smul_apply, hr]
    change LocalizedModule.liftOfLE _ _ _
      (LocalizedModule.mk ((f : A) ^ (-k).toNat • ((a : A) • (m : M))) _) =
        Localization.mk _ _ • LocalizedModule.liftOfLE _ _ _
          (LocalizedModule.mk ((f : A) ^ (-n).toNat • (m : M)) _)
    rw [tensorFraction_liftOfLE, tensorFraction_liftOfLE, LocalizedModule.mk_smul_mk]
    apply LocalizedModule.mk_eq.mpr
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, Submonoid.coe_mul, _root_.one_smul, smul_smul]
    congr 1
    calc
      _ = (a : A) * ((f : A) ^ d * (f : A) ^ (-k).toNat * (f : A) ^ n.toNat) := by ring
      _ = (a : A) * ((f : A) ^ k.toNat * (f : A) ^ (-n).toNat) := by rw [hp]
      _ = _ := by ring
  have ht : ((Proj.TwistedSections.twistMap 𝒜 a n).val.app _).hom t = r • t' := by
    apply Subtype.ext
    funext x
    apply Subtype.ext
    rw [tensorSection_smul_apply, hr]
    change LocalizedModule.map _ (LinearMap.mulLeft A (a : A))
      (LocalizedModule.liftOfLE _ _ _ (LocalizedModule.mk ((f : A) ^ n.toNat) _)) =
        Localization.mk _ _ • LocalizedModule.liftOfLE _ _ _
          (LocalizedModule.mk ((f : A) ^ k.toNat) _)
    rw [tensorFraction_liftOfLE, tensorFraction_liftOfLE, LocalizedModule.map_mk, LocalizedModule.mk_smul_mk]
    apply LocalizedModule.mk_eq.mpr
    refine ⟨1, ?_⟩
    simp only [Submonoid.smul_def, Submonoid.coe_mul, _root_.one_smul,
      LinearMap.mulLeft_apply, smul_eq_mul]
    calc
      _ = (a : A) * ((f : A) ^ d * (f : A) ^ (-k).toNat * (f : A) ^ n.toNat) := by ring
      _ = (a : A) * ((f : A) ^ k.toNat * (f : A) ^ (-n).toNat) := by rw [hp]
      _ = _ := by ring
  change tensorPureSection 𝒜 ℳ k _ s' t' =
    ((tensorActionMap 𝒜 ℳ a n).val.app _).hom
      (tensorPureSection 𝒜 ℳ n _ s t)
  rw [tensorActionMap_pure]
  change tensorPureSection 𝒜 ℳ k _ s' t' =
    tensorPureSection 𝒜 ℳ k _ s (((Proj.TwistedSections.twistMap 𝒜 a n).val.app _).hom t)
  rw [hs, ht]
  unfold tensorPureSection
  congr 1
  exact TensorProduct.smul_tmul
    (R := (Proj 𝒜).presheaf.obj (op (Proj.basicOpen 𝒜 (f : A)))) r s t'

set_option backward.isDefEq.respectTransparency false in
/-- The explicit tensor-section maps respect canonical homogeneous multiplication. -/
theorem tensorPresentation_isGraded (hcover : Proj.degreeOpen 𝒜 1 = ⊤) :
    (tensorPresentation 𝒜 ℳ hcover).IsGraded := by
  intro d n a m
  apply TopCat.Sheaf.eq_of_locally_eq'
    (⟨(tensorTwistSheaf 𝒜 ℳ ((d : ℤ) + n)).val.presheaf,
      (tensorTwistSheaf 𝒜 ℳ ((d : ℤ) + n)).isSheaf⟩ :
      TopCat.Sheaf AddCommGrpCat (Proj 𝒜))
    (fun f : 𝒜 1 ↦ Proj.basicOpen 𝒜 (f : A)) ⊤ (tensorSectionCoverι 𝒜)
    (by
      rw [← hcover]
      exact iSup₂_le fun f hf ↦ le_iSup
        (fun f : 𝒜 1 ↦ Proj.basicOpen 𝒜 (f : A)) ⟨f, hf⟩)
  intro f
  change (tensorTwistSheaf 𝒜 ℳ ((d : ℤ) + n)).val.map (tensorSectionCoverι 𝒜 f).op
    (tensorSectionMap 𝒜 ℳ hcover ((d : ℤ) + n) _) =
      (tensorTwistSheaf 𝒜 ℳ ((d : ℤ) + n)).val.map (tensorSectionCoverι 𝒜 f).op
        (((tensorActionMap 𝒜 ℳ a n).val.app (op ⊤)).hom
          (tensorSectionMap 𝒜 ℳ hcover n m))
  rw [tensorSectionMap_basicOpen, ← PresheafOfModules.naturality_apply,
    tensorSectionMap_basicOpen]
  exact tensorSectionOnBasicOpen_smul 𝒜 ℳ a n m f

/-- Stacks `0AG4`: the graded map to actual tensor-twist sections, with the canonical action. -/
@[stacks 0AG4 "canonical graded map to actual tensor-twist sections"]
def tensorGradedMap (hcover : Proj.degreeOpen 𝒜 1 = ⊤) :
    (⨁ n : ℤ, ℳ n) →ₗ[(⨁ d : ℕ, 𝒜 d)]
      (⨁ n : ℤ, tensorDegree 𝒜 ℳ n) :=
  Presentation.gradedMap (fun n : ℤ ↦ (ℳ n : Type u))
    (tensorPresentation 𝒜 ℳ hcover) (tensorPresentation_isGraded 𝒜 ℳ hcover)

/-- On a homogeneous summand the tensor graded map uses the specified tensor section. -/
@[simp]
theorem tensorGradedMap_of (hcover : Proj.degreeOpen 𝒜 1 = ⊤) (n : ℤ) (m : ℳ n) :
    tensorGradedMap 𝒜 ℳ hcover (DirectSum.of (fun i : ℤ ↦ (ℳ i : Type u)) n m) =
      DirectSum.of (tensorDegree 𝒜 ℳ) n
        (tensorSectionMap 𝒜 ℳ hcover n m) :=
  Presentation.gradedMap_of (fun i : ℤ ↦ (ℳ i : Type u))
    (tensorPresentation 𝒜 ℳ hcover) (tensorPresentation_isGraded 𝒜 ℳ hcover) n m

/-- Transport the shifted section map along a supplied comparison. This general transport
helper is independent of the canonical tensor construction `tensorSectionMap`. -/
noncomputable def toTensorTwist
    (comparisonIso : ∀ n : ℤ,
      ProjTwistFamily.tensorTwist (twistingSheaf 𝒜) (sheaf 𝒜 ℳ) n ≅
        sheaf 𝒜 (GradedModule.shiftGrading ℳ n))
    (n : ℤ) :
    AddCommGrpCat.of (ℳ n) ⟶
      AddCommGrpCat.of
        (Γ(ProjTwistFamily.tensorTwist (twistingSheaf 𝒜) (sheaf 𝒜 ℳ) n, ⊤)) :=
  AddCommGrpCat.ofHom <|
    Proj.AssociatedModule.Presentation.sectionMapOfIso
      (presentation 𝒜 ℳ) (comparisonIso n)

/-- For a finite graded module over a finite-type degree-one-generated graded ring with
Noetherian degree-zero part, the canonical maps to twisted global sections are isomorphisms in
all sufficiently large degrees. -/
@[stacks 0AG7 "eventual isomorphism to tensor-twist sections"]
theorem toTensorTwist_eventually_isIso
    [Algebra.FiniteType (𝒜 0) A] [IsNoetherianRing (𝒜 0)]
    (hgenerated : GradedAlgebra.GeneratedBy 𝒜 1)
    [DirectSum.Decomposition ℳ] [Module.Finite A M]
    (comparisonIso : ∀ n : ℤ,
      ProjTwistFamily.tensorTwist (twistingSheaf 𝒜) (sheaf 𝒜 ℳ) n ≅
        sheaf 𝒜 (GradedModule.shiftGrading ℳ n)) :
    ∃ b : ℤ, ∀ n : ℤ, b ≤ n →
      IsIso (toTensorTwist 𝒜 ℳ comparisonIso n) := sorry

end AlgebraicGeometry.Proj.AssociatedModule.ShiftedSections

namespace AlgebraicGeometry

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (ℳ : ℤ → Submodule ℤ M) [SetLike.GradedSMul 𝒜 ℳ]

/-- The actual associated sheaf of the grading translated by `n`. -/
abbrev projAssociatedTwist (n : ℤ) : (Proj 𝒜).Modules :=
  Proj.AssociatedModule.sheaf 𝒜 (GradedModule.shiftGrading ℳ n)

/-- The actual associated sheaf of the given graded module. -/
abbrev projAssociatedModuleSheaf : (Proj 𝒜).Modules :=
  Proj.AssociatedModule.sheaf 𝒜 ℳ

/-- The canonical graded map to sections of the actual shifted associated sheaves. -/
abbrev gradedModuleToProjAssociatedTwistGlobalSectionsMap [DirectSum.Decomposition ℳ] :
    (⨁ n : ℤ, ℳ n) →ₗ[(⨁ d : ℕ, 𝒜 d)]
      (⨁ n : ℤ, Γ(projAssociatedTwist 𝒜 ℳ n, ⊤)) :=
  Proj.AssociatedModule.ShiftedSections.gradedMap 𝒜 ℳ

end AlgebraicGeometry
