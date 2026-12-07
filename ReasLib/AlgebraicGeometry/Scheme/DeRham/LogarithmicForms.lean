module

public import ReasLib.Topology.Sheaf.GlobalSections.ConstantInteger
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham.Wedge
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.HodgeFiltration
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GeneratedSubobject.AddCommGrp
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.Algebra.Category.Ring.Sheaf.Units.Map
import Mathlib.Algebra.Homology.Single
import Mathlib.CategoryTheory.Limits.Types.Limits

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf ComplexShape Opposite

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}}

/-- The additive sheaf underlying the degree-`i` term of the relative de Rham complex. -/
abbrev additiveTerm (f : X ⟶ S) (i : ℕ) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (SheafOfModules.toSheaf
    (TopCat.Sheaf.ringSheafOfComm
      (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom))).obj
    (RingedSpace.DeRham.term f.toLRSHom.toShHom i)

/-- The additive-term abbreviation is the underlying additive sheaf of the corresponding
relative de Rham term. -/
theorem additiveTerm_def (f : X ⟶ S) (i : ℕ) :
    additiveTerm f i =
      (SheafOfModules.toSheaf
        (TopCat.Sheaf.ringSheafOfComm
          (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom))).obj
        (RingedSpace.DeRham.term f.toLRSHom.toShHom i) := rfl

/-- The local logarithmic `i`-form
`dlog(u₁) ∧ ⋯ ∧ dlog(uᵢ) = (∏ k, u k⁻¹) du₁ ∧ ⋯ ∧ duᵢ`. -/
noncomputable def logarithmicGenerator (f : X ⟶ S) (i : ℕ) (U : X.Opens)
    (a : Fin i → (Sheaf.unitsAddSheaf X.sheaf).1.obj (op U)) :
    (additiveTerm f i).1.obj (op U) :=
  SheafOfModules.RingedSite.DeRham.basic
    (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) i (op U)
    (∏ k, (Sheaf.unitsAddSheafUnit X.sheaf (a k))⁻¹).1
    (fun k ↦ Sheaf.unitsAddSheafValue X.sheaf (a k))

/-- The logarithmic generator is represented by the basic form whose coefficient is the
product of the inverse units. -/
theorem logarithmicGenerator_eq (f : X ⟶ S) (i : ℕ) (U : X.Opens)
    (a : Fin i → (Sheaf.unitsAddSheaf X.sheaf).1.obj (op U)) :
    logarithmicGenerator f i U a =
      SheafOfModules.RingedSite.DeRham.basic
        (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) i (op U)
        (∏ k, (Sheaf.unitsAddSheafUnit X.sheaf (a k))⁻¹).1
        (fun k ↦ Sheaf.unitsAddSheafValue X.sheaf (a k)) := rfl

namespace LogarithmicForms

/-- The constant-integer morphism whose image is the degree-zero logarithmic-form sheaf. -/
noncomputable def integerMap (f : X ⟶ S) :
    TopCat.Sheaf.constantIntegerSheaf X ⟶ additiveTerm f 0 :=
  (TopCat.Sheaf.constantIntegerHomEquivTopSection X (additiveTerm f 0)).symm
    (logarithmicGenerator f 0 ⊤ (fun k ↦ Fin.elim0 k))

/-- The sectionwise logarithmic differential before restricting its codomain to logarithmic
one-forms. -/
noncomputable def ambientDlogSection (f : X ⟶ S) (U : X.Opens) :
    (Sheaf.unitsAddSheaf X.sheaf).1.obj (op U) →
      (additiveTerm f 1).1.obj (op U) :=
  fun x ↦ logarithmicGenerator f 1 U (fun _ ↦ x)

/-- The ambient logarithmic differential preserves zero on sections. -/
theorem ambientDlogSection_zero (f : X ⟶ S) (U : X.Opens) :
    ambientDlogSection f U 0 = 0 := by
  unfold ambientDlogSection logarithmicGenerator
  unfold SheafOfModules.RingedSite.DeRham.basic
    SheafOfModules.RingedSite.DeRham.basicForm
  suffices h : PresheafOfModules.DeRham.basic
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom).hom 1 (op U)
      (∏ k : Fin 1, (Sheaf.unitsAddSheafUnit X.sheaf 0)⁻¹).1
      (fun _ ↦ Sheaf.unitsAddSheafValue X.sheaf 0) = 0 by
    rw (config := { transparency := .all }) [h, map_zero]
  let φ := RingedSpace.DeRham.structureMap f.toLRSHom.toShHom
  let A := (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom).1.obj (op U)
  let B := X.sheaf.1.obj (op U)
  letI := (φ.hom.app (op U)).hom.toAlgebra
  apply KaehlerDifferential.DeRham.toExterior_injective A B 1
  rw (config := { transparency := .all }) [map_zero, KaehlerDifferential.DeRham.toExterior_basic]
  simp [DifferentialOperator.DeRham.basicForm,
    DifferentialOperator.DeRham.exactForm, Sheaf.unitsAddSheafValue_zero]

/-- The ambient logarithmic differential preserves addition on sections. -/
theorem ambientDlogSection_add (f : X ⟶ S) (U : X.Opens)
    (x y : (Sheaf.unitsAddSheaf X.sheaf).1.obj (op U)) :
    ambientDlogSection f U (x + y) =
      ambientDlogSection f U x + ambientDlogSection f U y := by
  unfold ambientDlogSection logarithmicGenerator
    SheafOfModules.RingedSite.DeRham.basic
    SheafOfModules.RingedSite.DeRham.basicForm
  rw (config := { transparency := .all }) [← map_add]
  congr 1
  let φ := RingedSpace.DeRham.structureMap f.toLRSHom.toShHom
  let A := (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom).1.obj (op U)
  let B := X.sheaf.1.obj (op U)
  letI := (φ.hom.app (op U)).hom.toAlgebra
  apply KaehlerDifferential.DeRham.toExterior_injective A B 1
  rw (config := { transparency := .all }) [map_add, KaehlerDifferential.DeRham.toExterior_basic,
    KaehlerDifferential.DeRham.toExterior_basic,
    KaehlerDifferential.DeRham.toExterior_basic]
  have hu : Sheaf.unitsAddSheafUnit X.sheaf (x + y) =
      Sheaf.unitsAddSheafUnit X.sheaf x * Sheaf.unitsAddSheafUnit X.sheaf y := by
    apply Units.ext
    simp only [Units.val_mul, Sheaf.unitsAddSheafUnit_val,
      Sheaf.unitsAddSheafValue_add]
  simp only [DifferentialOperator.DeRham.basicForm,
    DifferentialOperator.DeRham.exactForm, Fin.prod_univ_one,
    Sheaf.unitsAddSheafValue_add, hu, mul_inv_rev, Units.val_mul,
    Derivation.leibniz, smul_add, smul_smul]
  have hxy :
      ((Sheaf.unitsAddSheafUnit X.sheaf y)⁻¹).val *
          ((Sheaf.unitsAddSheafUnit X.sheaf x)⁻¹).val *
          Sheaf.unitsAddSheafValue X.sheaf x =
        ((Sheaf.unitsAddSheafUnit X.sheaf y)⁻¹).val := by
    rw (config := { transparency := .all }) [← Sheaf.unitsAddSheafUnit_val, mul_assoc, Units.inv_mul, mul_one]
  have hyx :
      ((Sheaf.unitsAddSheafUnit X.sheaf y)⁻¹).val *
          ((Sheaf.unitsAddSheafUnit X.sheaf x)⁻¹).val *
          Sheaf.unitsAddSheafValue X.sheaf y =
        ((Sheaf.unitsAddSheafUnit X.sheaf x)⁻¹).val := by
    rw (config := { transparency := .all }) [← Sheaf.unitsAddSheafUnit_val, mul_right_comm, Units.inv_mul, one_mul]
  rw (config := { transparency := .all }) [hxy, hyx, add_comm]

/-- The additive homomorphism underlying the ambient logarithmic differential on an open. -/
noncomputable def ambientDlogSectionHom (f : X ⟶ S) (U : X.Opens) :
    (Sheaf.unitsAddSheaf X.sheaf).1.obj (op U) →+
      (additiveTerm f 1).1.obj (op U) where
  toFun := ambientDlogSection f U
  map_zero' := ambientDlogSection_zero f U
  map_add' := ambientDlogSection_add f U

/-- The ambient logarithmic differential commutes with restriction of sections. -/
theorem ambientDlog_naturality (f : X ⟶ S) {U V : X.Opensᵒᵖ} (r : U ⟶ V) :
    (Sheaf.unitsAddSheaf X.sheaf).1.map r ≫
        AddCommGrpCat.ofHom (ambientDlogSectionHom f V.unop) =
      AddCommGrpCat.ofHom (ambientDlogSectionHom f U.unop) ≫
        (additiveTerm f 1).1.map r := by
  apply ConcreteCategory.hom_ext
  intro x
  let φ := RingedSpace.DeRham.structureMap f.toLRSHom.toShHom
  let P := PresheafOfModules.DeRham.form φ.hom 1
  let η := (SheafOfModules.RingedSite.moduleSheafificationUnit X.sheaf).app P
  let b := PresheafOfModules.DeRham.basic φ.hom 1 U
    (∏ k : Fin 1, (Sheaf.unitsAddSheafUnit X.sheaf x)⁻¹).1
    (fun _ ↦ Sheaf.unitsAddSheafValue X.sheaf x)
  have hu : Sheaf.unitsAddSheafUnit X.sheaf
      (((Sheaf.unitsAddSheaf X.sheaf).1.map r).hom x) =
      Units.map (X.sheaf.1.map r).hom (Sheaf.unitsAddSheafUnit X.sheaf x) := by
    apply Units.ext
    simp only [Sheaf.unitsAddSheafUnit_val, Units.coe_map,
      Sheaf.unitsAddSheafValue_map]
    rfl
  have hb : P.map r b = PresheafOfModules.DeRham.basic φ.hom 1 V
      (∏ k : Fin 1,
        (Sheaf.unitsAddSheafUnit X.sheaf
          (((Sheaf.unitsAddSheaf X.sheaf).1.map r).hom x))⁻¹).1
      (fun _ ↦ Sheaf.unitsAddSheafValue X.sheaf
        (((Sheaf.unitsAddSheaf X.sheaf).1.map r).hom x)) := by
    change CommRingCat.DeRham.formMapApp
        (PresheafOfModules.DeRham.square φ.hom r) 1
        (CommRingCat.DeRham.basic (φ.hom.app U) 1 _ _) =
      CommRingCat.DeRham.basic (φ.hom.app V) 1 _ _
    rw [CommRingCat.DeRham.formMapApp_basic]
    simp only [Fin.prod_univ_one, hu, Units.coe_map_inv,
      Sheaf.unitsAddSheafValue_map]
    rfl
  exact (congrArg (fun t ↦ η.app V t) hb).symm.trans
    (PresheafOfModules.naturality_apply η r b)

/-- The canonical morphism `dlog : 𝒶_Xˣ ⟶ Ω¹_[X/S]` before taking its image. -/
noncomputable def ambientDlog (f : X ⟶ S) :
    Sheaf.unitsAddSheaf X.sheaf ⟶ additiveTerm f 1 :=
  ObjectProperty.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom (ambientDlogSectionHom f U.unop)
      naturality := fun {_ _} r ↦ ambientDlog_naturality f r }

end LogarithmicForms

/-- The additive subsheaf `Ωⁱ_[X/S,log]`: in degrees zero and one it is the canonical
image presentation, and in higher degrees it is generated by local logarithmic wedges. -/
noncomputable def logarithmicForms (f : X ⟶ S) :
    (i : ℕ) → Subobject (additiveTerm f i)
  | 0 => imageSubobject (LogarithmicForms.integerMap f)
  | 1 => imageSubobject (LogarithmicForms.ambientDlog f)
  | Nat.succ (Nat.succ i) =>
      AddCommGrpSubobject.generatedBySections (additiveTerm f (i + 2))
        (fun a : Σ U : X.Opens,
          Fin (i + 2) → (Sheaf.unitsAddSheaf X.sheaf).1.obj (op U) ↦ a.1)
        (fun a ↦ logarithmicGenerator f (i + 2) a.1 a.2)

namespace LogarithmicForms

/-- A section lifting to every member of an intersection lifts to the intersection itself.
The lift is obtained from the wide pullback, since evaluation preserves limits. -/
theorem section_lifts_sInf
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (A : Set (Subobject F)) (U : X.Opensᵒᵖ) (s : F.1.obj U)
    (hs : ∀ G ∈ A, ∃ x : (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj U,
      (G.arrow.hom.app U).hom x = s) :
    ∃ x : (Subobject.sInf A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj U,
      ((Subobject.sInf A).arrow.hom.app U).hom x = s := by
  classical
  let E := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
    (evaluation X.Opensᵒᵖ AddCommGrpCat.{u}).obj U ⋙ CategoryTheory.forget AddCommGrpCat
  let fam : (Subobject.wideCospan A ⋙ E).sections := by
    refine ⟨(fun j ↦ ?_), ?_⟩
    · cases j with
      | none => exact s
      | some j =>
        exact (hs ((equivShrink (Subobject F)).symm j) (by
          rcases j with ⟨_, G, hG, rfl⟩
          simpa using hG)).choose
    · intro j j' r
      cases r with
      | id j => rfl
      | term j => exact (hs _ (by
          rcases j with ⟨_, G, hG, rfl⟩
          simpa using hG)).choose_spec
  let t := isLimitOfPreserves E (limit.isLimit (Subobject.wideCospan A))
  let x := (Types.isLimitEquivSections t).symm fam
  refine ⟨(((Subobject.underlyingIso (Subobject.widePullbackι A)).inv.hom.app U).hom x), ?_⟩
  change ((((Subobject.underlyingIso (Subobject.widePullbackι A)).inv ≫
    (Subobject.mk (Subobject.widePullbackι A)).arrow).hom.app U).hom x) = s
  rw [Subobject.underlyingIso_arrow]
  exact Types.isLimitEquivSections_symm_apply t fam none

/-- Sectionwise lifts through a subsheaf inclusion assemble uniquely into a factorization,
so the categorical image is contained in that subsheaf. -/
theorem image_le_of_section_lifts
    {F H : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (g : H ⟶ F) (G : Subobject F)
    (hG : ∀ (U : X.Opensᵒᵖ) (x : H.1.obj U),
      ∃ z : (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj U,
        (G.arrow.hom.app U).hom z = (g.hom.app U).hom x) :
    imageSubobject g ≤ G := by
  classical
  choose l hl using hG
  have hinj (U : X.Opensᵒᵖ) : Function.Injective (G.arrow.hom.app U) :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  let h : H ⟶ (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    ObjectProperty.homMk
      { app := fun U ↦ AddCommGrpCat.ofHom
          { toFun := l U
            map_zero' := by
              apply hinj U
              simpa only [map_zero] using hl U 0
            map_add' := by
              intro x y
              apply hinj U
              simp only [map_add, hl] }
        naturality := by
          intro U V r
          apply ConcreteCategory.hom_ext
          intro x
          apply hinj V
          change (G.arrow.hom.app V).hom (l V ((H.1.map r).hom x)) =
            (G.arrow.hom.app V).hom (((G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.map r).hom (l U x))
          rw [hl]
          have hn : (G.arrow.hom.app V).hom
              (((G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.map r).hom
                (l U x)) =
              (F.1.map r).hom ((G.arrow.hom.app U).hom (l U x)) :=
            ConcreteCategory.congr_hom (G.arrow.hom.naturality r) (l U x)
          rw [hn, hl]
          exact ConcreteCategory.congr_hom (g.hom.naturality r) x }
  exact imageSubobject_le g h (by
    apply ObjectProperty.hom_ext
    ext U x
    exact hl U x)

/-- For positive degree, logarithmic forms are the least additive subsheaf containing the
local wedges `dlog(u₁) ∧ ⋯ ∧ dlog(uᵢ)`. -/
theorem positive_isLeast (f : X ⟶ S) (i : ℕ) (hi : 0 < i) :
    IsLeast
      {G : Subobject (additiveTerm f i) |
        AddCommGrpSubobject.ContainsSections G
          (fun a : Σ U : X.Opens,
            Fin i → (Sheaf.unitsAddSheaf X.sheaf).1.obj (op U) ↦ a.1)
          (fun a ↦ logarithmicGenerator f i a.1 a.2)}
      (logarithmicForms f i) := by
  rcases i with _ | i
  · exact (Nat.lt_irrefl 0 hi).elim
  rcases i with _ | i
  · constructor
    · intro a
      refine ⟨((factorThruImageSubobject (ambientDlog f)).hom.app (op a.1)).hom
        (a.2 0), ?_⟩
      have h := ConcreteCategory.congr_hom
        (congrArg (fun g ↦ g.hom.app (op a.1)) (imageSubobject_arrow_comp (ambientDlog f)))
        (a.2 0)
      change ((logarithmicForms f 1).arrow.hom.app (op a.1)).hom
        (((factorThruImageSubobject (ambientDlog f)).hom.app (op a.1)).hom (a.2 0)) =
          ambientDlogSection f a.1 (a.2 0) at h
      rw (config := { transparency := .all }) [h]
      unfold ambientDlogSection
      congr 1
      funext k
      apply congrArg a.2
      apply Fin.ext
      exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)).symm
    · intro G hG
      apply image_le_of_section_lifts (ambientDlog f) G
      intro U x
      exact hG ⟨U.unop, fun _ ↦ x⟩
  · constructor
    · intro a
      exact section_lifts_sInf _ (op a.1)
        (logarithmicGenerator f (i + 2) a.1 a.2) (fun G hG ↦ hG a)
    · intro G hG
      exact Subobject.sInf_le _ G hG

/-- Degree-zero logarithmic forms are the image of the constant-integer morphism. -/
theorem zero_eq_image (f : X ⟶ S) :
    logarithmicForms f 0 = imageSubobject (integerMap f) := rfl

/-- Degree-one logarithmic forms are the image of the ambient logarithmic differential. -/
theorem one_eq_image (f : X ⟶ S) :
    logarithmicForms f 1 = imageSubobject (ambientDlog f) := rfl

/-- The canonical logarithmic differential with codomain the degree-one logarithmic-form
subsheaf. -/
noncomputable def dlog (f : X ⟶ S) :
    Sheaf.unitsAddSheaf X.sheaf ⟶
      (logarithmicForms f 1 :
        Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  factorThruImageSubobject (ambientDlog f)

/-- The logarithmic differential followed by the subsheaf inclusion is the ambient
logarithmic differential. -/
theorem dlog_arrow (f : X ⟶ S) :
    dlog f ≫ (logarithmicForms f 1).arrow = ambientDlog f := by
  exact imageSubobject_arrow_comp (ambientDlog f)

/-- The relative de Rham complex after forgetting its module structure and retaining its
underlying sheaves of additive groups. -/
abbrev additiveComplex (f : X ⟶ S) :
    CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ :=
  ((SheafOfModules.toSheaf
      (TopCat.Sheaf.ringSheafOfComm
        (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom))).mapHomologicalComplex (up ℕ)).obj
    (RingedSpace.DeRham.complex f.toLRSHom.toShHom)

/-- The additive complex has the additive sheaf underlying `Ωⁱ_[X/S]` in degree `i`. -/
theorem additiveComplex_X (f : X ⟶ S) (i : ℕ) :
    (additiveComplex f).X i = additiveTerm f i := rfl

/-- The relative de Rham differential vanishes on every logarithmic-form subsheaf. -/
theorem closed (f : X ⟶ S) (i k : ℕ) (hik : (up ℕ).Rel i k) :
    (logarithmicForms f i).arrow ≫ (additiveComplex f).d i k = 0 := sorry

/-- The canonical map from logarithmic `i`-forms placed in degree `i` to the relative de Rham
complex. -/
noncomputable def toDeRham (f : X ⟶ S) (i : ℕ) :
    (HomologicalComplex.single _ (up ℕ) i).obj
        (logarithmicForms f i :
          Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ⟶
      additiveComplex f :=
  HomologicalComplex.mkHomFromSingle (logarithmicForms f i).arrow (closed f i)

/-- The degree-`i` component of `toDeRham` is the logarithmic-subsheaf inclusion. -/
theorem toDeRham_f (f : X ⟶ S) (i : ℕ) :
    (toDeRham f i).f i =
      (HomologicalComplex.singleObjXSelf (up ℕ) i
        (logarithmicForms f i :
          Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})).hom ≫
        (logarithmicForms f i).arrow := by
  exact HomologicalComplex.mkHomFromSingle_f _ _

/-- The ambient wedge of two local logarithmic sections. -/
noncomputable def ambientWedgeSection (f : X ⟶ S) (i j : ℕ) (U : X.Opens)
    (x : (logarithmicForms f i :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U))
    (y : (logarithmicForms f j :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U)) :
    (additiveTerm f (i + j)).1.obj (op U) :=
  ((SheafOfModules.RingedSite.DeRham.wedgeComponent
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) i j).val.app (op U)).hom
    (SheafOfModules.RingedSite.tensorSection
      (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom) (op U)
      (((logarithmicForms f i).arrow.hom.app (op U)).hom x)
      (((logarithmicForms f j).arrow.hom.app (op U)).hom y))

/-- The ambient logarithmic wedge preserves zero in its right argument. -/
theorem ambientWedgeSection_zero_right (f : X ⟶ S) (i j : ℕ) (U : X.Opens)
    (x : (logarithmicForms f i :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U)) :
    ambientWedgeSection f i j U x 0 = 0 := by
  unfold ambientWedgeSection SheafOfModules.RingedSite.tensorSection
  rw (config := { transparency := .all })
    [map_zero, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]

/-- The ambient logarithmic wedge preserves addition in its right argument. -/
theorem ambientWedgeSection_add_right (f : X ⟶ S) (i j : ℕ) (U : X.Opens)
    (x : (logarithmicForms f i :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U))
    (y y' : (logarithmicForms f j :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U)) :
    ambientWedgeSection f i j U x (y + y') =
      ambientWedgeSection f i j U x y + ambientWedgeSection f i j U x y' := by
  unfold ambientWedgeSection SheafOfModules.RingedSite.tensorSection
  rw (config := { transparency := .all })
    [map_add, TensorProduct.tmul_add, map_add, map_add, map_add]

/-- Ambient wedge with a fixed left logarithmic section, as an additive homomorphism. -/
noncomputable def ambientWedgeRight (f : X ⟶ S) (i j : ℕ) (U : X.Opens)
    (x : (logarithmicForms f i :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U)) :
    (logarithmicForms f j :
        Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U) →+
      (additiveTerm f (i + j)).1.obj (op U) where
  toFun := ambientWedgeSection f i j U x
  map_zero' := ambientWedgeSection_zero_right f i j U x
  map_add' := ambientWedgeSection_add_right f i j U x

/-- Ambient wedge with the zero left section is the zero additive homomorphism. -/
theorem ambientWedgeRight_zero (f : X ⟶ S) (i j : ℕ) (U : X.Opens) :
    ambientWedgeRight f i j U 0 = 0 := by
  ext y
  change ambientWedgeSection f i j U 0 y = 0
  unfold ambientWedgeSection SheafOfModules.RingedSite.tensorSection
  rw (config := { transparency := .all })
    [map_zero, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]

/-- Ambient wedge is additive in its left section. -/
theorem ambientWedgeRight_add (f : X ⟶ S) (i j : ℕ) (U : X.Opens)
    (x x' : (logarithmicForms f i :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U)) :
    ambientWedgeRight f i j U (x + x') =
      ambientWedgeRight f i j U x + ambientWedgeRight f i j U x' := by
  ext y
  change ambientWedgeSection f i j U (x + x') y =
    ambientWedgeSection f i j U x y + ambientWedgeSection f i j U x' y
  unfold ambientWedgeSection SheafOfModules.RingedSite.tensorSection
  rw (config := { transparency := .all })
    [map_add, TensorProduct.add_tmul, map_add, map_add, map_add]

/-- The sectionwise biadditive ambient wedge on logarithmic forms. -/
noncomputable def ambientWedgeMap (f : X ⟶ S) (i j : ℕ) (U : X.Opens) :
    (logarithmicForms f i :
        Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U) →+
      (logarithmicForms f j :
          Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U) →+
        (additiveTerm f (i + j)).1.obj (op U) where
  toFun := ambientWedgeRight f i j U
  map_zero' := ambientWedgeRight_zero f i j U
  map_add' := ambientWedgeRight_add f i j U

/-- The ambient logarithmic wedge commutes with restriction. -/
theorem ambientWedgeMap_naturality (f : X ⟶ S) (i j : ℕ)
    {U V : X.Opensᵒᵖ} (r : U ⟶ V)
    (x : (logarithmicForms f i :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj U)
    (y : (logarithmicForms f j :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj U) :
    ((additiveTerm f (i + j)).1.map r).hom (ambientWedgeMap f i j U.unop x y) =
      ambientWedgeMap f i j V.unop
        (((logarithmicForms f i :
          Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.map r).hom x)
        (((logarithmicForms f j :
          Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.map r).hom y) := by
  let φ := RingedSpace.DeRham.structureMap f.toLRSHom.toShHom
  let 𝒪 := RingedSpace.DeRham.coefficients f.toLRSHom.toShHom
  let F := SheafOfModules.RingedSite.DeRham.term.{u, u} φ i
  let G := SheafOfModules.RingedSite.DeRham.term.{u, u} φ j
  let w := (SheafOfModules.RingedSite.DeRham.wedgeComponent.{u, u} φ i j).val
  let a := ((logarithmicForms f i).arrow.hom.app U).hom x
  let b := ((logarithmicForms f j).arrow.hom.app U).hom y
  have hx := ConcreteCategory.congr_hom
    ((logarithmicForms f i).arrow.hom.naturality r) x
  have hy := ConcreteCategory.congr_hom
    ((logarithmicForms f j).arrow.hom.naturality r) y
  have ht := SheafOfModules.RingedSite.tensorSection_map
    (F := F) (G := G) 𝒪 r a b
  have hw := PresheafOfModules.naturality_apply w r
    (SheafOfModules.RingedSite.tensorSection 𝒪 U a b)
  have hxy : SheafOfModules.RingedSite.tensorSection 𝒪 V
      ((F.val.map r).hom a) ((G.val.map r).hom b) =
      SheafOfModules.RingedSite.tensorSection 𝒪 V
        (((logarithmicForms f i).arrow.hom.app V).hom
          (((logarithmicForms f i :
            Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.map r).hom x))
        (((logarithmicForms f j).arrow.hom.app V).hom
          (((logarithmicForms f j :
            Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.map r).hom y)) :=
    congrArg₂ (SheafOfModules.RingedSite.tensorSection 𝒪 V) hx.symm hy.symm
  exact hw.symm.trans ((congrArg (fun t ↦ w.app V t) ht).trans
    (congrArg (fun t ↦ w.app V t) hxy))

/-- Every ambient wedge of logarithmic forms lies in the logarithmic-form subsheaf. -/
theorem ambientWedgeMap_mem (f : X ⟶ S) (i j : ℕ) (U : X.Opens)
    (x : (logarithmicForms f i :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U))
    (y : (logarithmicForms f j :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U)) :
    ∃ z : (logarithmicForms f (i + j) :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U),
      ((logarithmicForms f (i + j)).arrow.hom.app (op U)).hom z =
        ambientWedgeMap f i j U x y := sorry

/-- A logarithmic wedge map is explicit sectionwise biadditive ambient data, together with
the proof that its values lie in the logarithmic subsheaf and its restriction and ambient-wedge
laws. This avoids choosing representatives of sections of a categorical subobject. -/
structure WedgeMap (f : X ⟶ S) where
  /-- The ambient value of the sectionwise biadditive logarithmic wedge. -/
  map : ∀ (i j : ℕ) (U : X.Opens),
    (logarithmicForms f i :
        Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U) →+
      (logarithmicForms f j :
          Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U) →+
        (additiveTerm f (i + j)).1.obj (op U)
  /-- Every ambient value is represented by a section of the logarithmic subsheaf. -/
  mem : ∀ (i j : ℕ) (U : X.Opens)
    (x : (logarithmicForms f i :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U))
    (y : (logarithmicForms f j :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U)),
    ∃ z : (logarithmicForms f (i + j) :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U),
      ((logarithmicForms f (i + j)).arrow.hom.app (op U)).hom z = map i j U x y
  /-- The sectionwise maps commute with restriction. -/
  naturality : ∀ (i j : ℕ) {U V : X.Opensᵒᵖ} (r : U ⟶ V)
    (x : (logarithmicForms f i :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj U)
    (y : (logarithmicForms f j :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj U),
    ((additiveTerm f (i + j)).1.map r).hom (map i j U.unop x y) =
      map i j V.unop
        (((logarithmicForms f i :
          Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.map r).hom x)
        (((logarithmicForms f j :
          Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.map r).hom y)
  /-- The explicit ambient value is the ambient de Rham wedge. -/
  arrow : ∀ (i j : ℕ) (U : X.Opens)
    (x : (logarithmicForms f i :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U))
    (y : (logarithmicForms f j :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U)),
    map i j U x y = ambientWedgeMap f i j U x y

/-- The canonical logarithmic wedge, whose non-proof data is the explicit ambient wedge. -/
noncomputable def wedge (f : X ⟶ S) : WedgeMap f where
  map := ambientWedgeMap f
  mem := ambientWedgeMap_mem f
  naturality := ambientWedgeMap_naturality f
  arrow := fun _ _ _ _ _ ↦ rfl

/-- Logarithmic wedge maps are determined by their sectionwise map data. -/
@[ext]
theorem WedgeMap.ext {f : X ⟶ S} {W W' : WedgeMap f} (h : W.map = W'.map) :
    W = W' := by
  cases W
  cases W'
  cases h
  rfl

/-- The explicit logarithmic wedge agrees with the ambient de Rham wedge after inclusion. -/
theorem wedge_arrow (f : X ⟶ S) (i j : ℕ) (U : X.Opens)
    (x : (logarithmicForms f i :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U))
    (y : (logarithmicForms f j :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U)) :
    (wedge f).map i j U x y = ambientWedgeMap f i j U x y := rfl

/-- Every logarithmic wedge map compatible with the ambient wedge is the canonical one. -/
theorem wedge_unique (f : X ⟶ S) (W : WedgeMap f) : W = wedge f := by
  apply WedgeMap.ext
  funext i j U
  apply AddMonoidHom.ext
  intro x
  apply AddMonoidHom.ext
  intro y
  exact W.arrow i j U x y

/-- Applying `toDeRham` to any logarithmic representative of the canonical wedge gives the
ambient wedge in the relative de Rham complex. -/
theorem toDeRham_wedge (f : X ⟶ S) (i j : ℕ) (U : X.Opens)
    (x : (logarithmicForms f i :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U))
    (y : (logarithmicForms f j :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U))
    (z : (logarithmicForms f (i + j) :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).1.obj (op U))
    (hz : ((logarithmicForms f (i + j)).arrow.hom.app (op U)).hom z =
      (wedge f).map i j U x y) :
    ((((HomologicalComplex.singleObjXSelf (up ℕ) (i + j)
        (logarithmicForms f (i + j) :
          Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})).inv ≫
      (toDeRham f (i + j)).f (i + j)).hom.app (op U)).hom
        z) = ambientWedgeMap f i j U x y := by
  rw (config := { transparency := .all }) [toDeRham_f, Iso.inv_hom_id_assoc]
  exact hz

end LogarithmicForms

end AlgebraicGeometry.Scheme.DeRham
