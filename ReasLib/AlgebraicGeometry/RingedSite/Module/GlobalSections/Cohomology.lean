module

public import ReasLib.Algebra.Homology.DerivedCategory.Resolution.Hom
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Global cohomology of module sheaves on ringed sites

Module-valued global cohomology is `Ext` from the structure sheaf, regarded as the unit module.
This file exposes the functor, its value, and its action on morphisms so later constructions can
use one canonical owner instead of repeating the `Ext` expression.  It also constructs the native
module-valued right-derived model, its two-sided injective-resolution computation, and the
Ext-to-Hom-complex computation.  Explicit unit-Hom/sections and forgetful comparisons
connect these models without selecting an isomorphism from an admitted existence statement.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleSections

universe z

open CategoryTheory.Limits Opposite

variable (X : RingedSite.{u, v, w}) [UnivLE.{u, w}] [UnivLE.{u, z}]

/-- A section of the limit is exactly a compatible family of local sections. -/
def sectionsEquiv (F : ModuleCat.{z} X) :
    moduleGlobalSectionsObject.{z} X F ≃ F.sections :=
  Types.isLimitEquivSections
    (isLimitOfPreserves
      (forget (_root_.ModuleCat.{z} (globalSectionsRing X)))
      (limit.isLimit (moduleGlobalSectionsDiagram X F)))

end RingedSite.Hom.ModuleSections

namespace SheafOfModules.Cohomology

open CategoryTheory CategoryTheory.Abelian Opposite

universe uC vC wR eM eS

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{wR}]

set_option backward.isDefEq.respectTransparency false in
/-- A morphism from the integer sheaf is determined by its local value on `1`.
The reverse map sends an integer `n` to `n • s`, then uses sheafification.
No global-sections functor or bound on the universe of the site is needed. -/
def integerHomSectionsEquivOnSite (R : Sheaf J RingCat.{wR})
    (F : SheafOfModules.{wR} R) :
    (constantIntegerSheaf J ⟶ (SheafOfModules.toSheaf R).obj F) ≃ F.sections :=
  ((sheafificationAdjunction J AddCommGrpCat.{wR}).homEquiv
    ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{wR} ℤ)))
    ((SheafOfModules.toSheaf R).obj F)).trans
    { toFun := fun f ↦
        { val := fun U ↦ (f.app U).hom (ULift.up (1 : ℤ))
          property := by
            intro U V g
            exact (ConcreteCategory.congr_hom (f.naturality g)
              (ULift.up (1 : ℤ))).symm }
      invFun := fun s ↦
        { app := fun U ↦ AddCommGrpCat.ofHom
            { toFun := fun n ↦ n.down • s.val U
              map_zero' := zero_zsmul _
              map_add' := fun a b ↦ add_zsmul _ _ _ }
          naturality := by
            intro U V g
            ext n
            change n.down • s.val V = (F.val.map g).hom (n.down • s.val U)
            rw [map_zsmul]
            exact congrArg (fun x ↦ n.down • x) (s.property g).symm }
      left_inv := fun f ↦ by
        apply NatTrans.ext
        funext U
        apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
        change (1 : ℤ) • (f.app U).hom (ULift.up (1 : ℤ)) =
          (f.app U).hom (ULift.up (1 : ℤ))
        exact one_zsmul _
      right_inv := fun s ↦ by
        apply Subtype.ext
        funext U
        exact one_zsmul (s.val U) }

end SheafOfModules.Cohomology

namespace CategoryTheory.InjectiveResolution

open CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroObject C] [Preadditive C]
    {D : Type uD} [Category.{vD} D] [HasZeroObject D] [Preadditive D]
    [CategoryWithHomology D]
    {F : C} (I : InjectiveResolution F) (G : C ⥤ D) [G.Additive]

/-- Applying an additive functor to the integer extension of a resolution and
restricting to nonnegative degrees recovers the original mapped resolution.
There is no bound relating the universe of `C` to that of `D`. -/
def mapCochainRestrictionIso :
    (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex).restriction
      ComplexShape.embeddingUpNat) ≅
      (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ G.mapIso (I.cochainComplexXIso (n : ℤ) n rfl))
    (fun i j _ ↦ by
      change G.map _ ≫ G.map _ = G.map _ ≫ G.map _
      rw [← G.map_comp, ← G.map_comp]
      apply G.congr_map
      change (I.cochainComplexXIso (i : ℤ) i rfl).hom ≫ I.cocomplex.d i j =
        I.cochainComplex.d (i : ℤ) (j : ℤ) ≫ (I.cochainComplexXIso (j : ℤ) j rfl).hom
      rw [I.cochainComplex_d (i : ℤ) (j : ℤ) i j rfl rfl]
      simp)

/-- The integer and natural-number computations of mapped resolution homology
agree in every nonnegative degree. All maps come from the actual restriction
of the resolution, including its zero negative term in degree zero. -/
def mapCochainHomologyIso : (p : ℕ) →
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex).homology
        (p : ℤ) ≅
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology p
  | 0 => by
      let K := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
      have hprev : (ComplexShape.up ℤ).prev 0 = (-1 : ℤ) :=
        (ComplexShape.up ℤ).prev_eq' (by decide)
      have hd : K.d (-1) 0 = 0 :=
        (CochainComplex.isZero_of_isStrictlyGE K 0 (-1) (by decide)).eq_of_src _ _
      exact (K.isoHomologyπ (-1) 0 hprev hd).symm ≪≫
        (K.restrictionCyclesIso ComplexShape.embeddingUpNat 0 1
          (CochainComplex.next ℕ 0) rfl rfl (CochainComplex.next ℤ 0)).symm ≪≫
        CochainComplex.isoHomologyπ₀ (K.restriction ComplexShape.embeddingUpNat) ≪≫
        HomologicalComplex.homologyMapIso (I.mapCochainRestrictionIso G) 0
  | q + 1 => by
      let K := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
      exact (K.restrictionHomologyIso ComplexShape.embeddingUpNat q (q + 1) (q + 2)
          ((ComplexShape.up ℕ).prev_eq' (by rfl))
          ((ComplexShape.up ℕ).next_eq' (by rfl)) rfl rfl rfl
          ((ComplexShape.up ℤ).prev_eq' (by simp))
          ((ComplexShape.up ℤ).next_eq' (by simp; omega))).symm ≪≫
        HomologicalComplex.homologyMapIso (I.mapCochainRestrictionIso G) (q + 1)

end CategoryTheory.InjectiveResolution

namespace RingedSite.Hom.ModuleSections

open CategoryTheory.Limits Opposite

variable (X : RingedSite.{u, v, w}) [UnivLE.{u, w}]

/-- Evaluate a unit-module morphism at `1`, then assemble its compatible local sections
using the limiting cone.  The inverse sends a family `s` to `r ↦ r • s`. -/
def unitHomSectionsEquiv (F : ModuleCat.{w} X) :
    (SheafOfModules.unit X.structureSheaf ⟶ F) ≃ moduleGlobalSectionsObject.{w} X F :=
  F.unitHomEquiv.trans (sectionsEquiv X F).symm

@[simp]
theorem unitHomSectionsEquiv_π (F : ModuleCat.{w} X)
    (f : SheafOfModules.unit X.structureSheaf ⟶ F) (U : X.carrierᵒᵖ) :
    (limit.π (moduleGlobalSectionsDiagram.{w} X F) U).hom
        (unitHomSectionsEquiv X F f) = f.val.app U (1 : X.structureSheaf.obj.obj U) :=
by
  exact Types.isLimitEquivSections_symm_apply
    (isLimitOfPreserves
      (forget (_root_.ModuleCat.{w} (globalSectionsRing X)))
      (limit.isLimit (moduleGlobalSectionsDiagram.{w} X F))) (F.unitHomEquiv f) U

@[simp]
theorem unitHomSectionsEquiv_symm_π (F : ModuleCat.{w} X)
    (x : moduleGlobalSectionsObject.{w} X F) (U : X.carrierᵒᵖ) :
    ((unitHomSectionsEquiv X F).symm x).val.app U
        (1 : X.structureSheaf.obj.obj U) =
      (limit.π (moduleGlobalSectionsDiagram.{w} X F) U).hom x :=
  congrArg (fun s ↦ s.val U) (F.unitHomEquiv.apply_symm_apply (sectionsEquiv X F x))

/-- The unit-Hom/sections identification respects addition in both directions. -/
def unitHomSectionsAddEquiv (F : ModuleCat.{w} X) :
    (SheafOfModules.unit X.structureSheaf ⟶ F) ≃+ moduleGlobalSectionsObject.{w} X F :=
  AddEquiv.symm
    { toEquiv := (unitHomSectionsEquiv X F).symm
      map_add' x y := by
        apply F.unitHomEquiv.injective
        apply PresheafOfModules.sections_ext
        intro U
        change ((unitHomSectionsEquiv X F).symm (x + y)).val.app U
            (1 : X.structureSheaf.obj.obj U) =
          ((unitHomSectionsEquiv X F).symm x).val.app U (1 : X.structureSheaf.obj.obj U) +
            ((unitHomSectionsEquiv X F).symm y).val.app U (1 : X.structureSheaf.obj.obj U)
        rw [unitHomSectionsEquiv_symm_π, unitHomSectionsEquiv_symm_π,
          unitHomSectionsEquiv_symm_π]
        exact (limit.π (moduleGlobalSectionsDiagram.{w} X F) U).hom.map_add x y }

/-- Naturality in the coefficient module, including the differentials of a resolution. -/
theorem unitHomSectionsAddEquiv_naturality {F G : ModuleCat.{w} X}
    (f : SheafOfModules.unit X.structureSheaf ⟶ F) (g : F ⟶ G) :
    unitHomSectionsAddEquiv X G (f ≫ g) =
      ((moduleGlobalSectionsFunctor.{w} X).map g).hom (unitHomSectionsAddEquiv X F f) := by
  apply Concrete.limit_ext (moduleGlobalSectionsDiagram.{w} X G)
  intro U
  change (limit.π (moduleGlobalSectionsDiagram.{w} X G) U).hom
      (unitHomSectionsEquiv X G (f ≫ g)) = _
  rw [unitHomSectionsEquiv_π]
  have h := ConcreteCategory.congr_hom
    (limMap_π (moduleGlobalSectionsDiagramMap X g) U)
    (unitHomSectionsEquiv X F f)
  calc
    _ = (g.val.app U).hom
        ((limit.π (moduleGlobalSectionsDiagram.{w} X F) U).hom
          (unitHomSectionsEquiv X F f)) :=
      congrArg (fun t ↦ (g.val.app U).hom t) (unitHomSectionsEquiv_π X F f U).symm
    _ = _ := h.symm

/-- A global scalar acts on the unit module by right multiplication.  Right multiplication
is linear even when the structure sheaf is a sheaf of noncommutative rings. -/
def unitScalar (a : globalSectionsRing X) :
    SheafOfModules.unit X.structureSheaf ⟶ SheafOfModules.unit X.structureSheaf :=
  (SheafOfModules.unit X.structureSheaf).unitHomEquiv.symm
    ⟨fun U ↦ ((globalSectionsRingHom X).app U).hom a, by
      intro U V f
      exact ConcreteCategory.congr_hom (limit.w X.structureSheaf.obj f) a⟩

@[simp]
theorem unitScalar_one (a : globalSectionsRing X) (U : X.carrierᵒᵖ) :
    (unitScalar X a).val.app U (1 : X.structureSheaf.obj.obj U) =
      ((globalSectionsRingHom X).app U).hom a :=
  congrArg (fun s ↦ s.val U)
    ((SheafOfModules.unit X.structureSheaf).unitHomEquiv.apply_symm_apply _)

theorem unitScalar_apply (a : globalSectionsRing X) (U : X.carrierᵒᵖ)
    (r : X.structureSheaf.obj.obj U) :
    (unitScalar X a).val.app U r = r * ((globalSectionsRingHom X).app U).hom a := by
  have h := ((unitScalar X a).val.app U).hom.map_smul r (1 : X.structureSheaf.obj.obj U)
  change (unitScalar X a).val.app U (r * 1) =
    r * (show X.structureSheaf.obj.obj U from
      (unitScalar X a).val.app U (1 : X.structureSheaf.obj.obj U)) at h
  exact (congrArg (fun t : X.structureSheaf.obj.obj U ↦ (unitScalar X a).val.app U t)
      (mul_one r)).symm.trans
    (h.trans (congrArg (fun t : X.structureSheaf.obj.obj U ↦ r * t) (unitScalar_one X a U)))

@[simp]
theorem unitScalar_zero : unitScalar X 0 = 0 := by
  apply (SheafOfModules.unit X.structureSheaf).unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  change (unitScalar X 0).val.app U (1 : X.structureSheaf.obj.obj U) = 0
  rw [unitScalar_one]
  exact ((globalSectionsRingHom X).app U).hom.map_zero

@[simp]
theorem unitScalar_unit : unitScalar X 1 = 𝟙 _ := by
  apply (SheafOfModules.unit X.structureSheaf).unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  change (unitScalar X 1).val.app U (1 : X.structureSheaf.obj.obj U) = (1 : X.structureSheaf.obj.obj U)
  rw [unitScalar_one]
  exact ((globalSectionsRingHom X).app U).hom.map_one

theorem unitScalar_add (a b : globalSectionsRing X) :
    unitScalar X (a + b) = unitScalar X a + unitScalar X b := by
  apply (SheafOfModules.unit X.structureSheaf).unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  change (unitScalar X (a + b)).val.app U (1 : X.structureSheaf.obj.obj U) =
    (unitScalar X a).val.app U (1 : X.structureSheaf.obj.obj U) + (unitScalar X b).val.app U (1 : X.structureSheaf.obj.obj U)
  rw [unitScalar_one, unitScalar_one, unitScalar_one]
  exact ((globalSectionsRingHom X).app U).hom.map_add a b

theorem unitScalar_mul (a b : globalSectionsRing X) :
    unitScalar X (a * b) = unitScalar X a ≫ unitScalar X b := by
  apply (SheafOfModules.unit X.structureSheaf).unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  change (unitScalar X (a * b)).val.app U (1 : X.structureSheaf.obj.obj U) =
    (unitScalar X b).val.app U ((unitScalar X a).val.app U (1 : X.structureSheaf.obj.obj U))
  rw [unitScalar_one, unitScalar_apply, unitScalar_one]
  exact ((globalSectionsRingHom X).app U).hom.map_mul a b

/-- Evaluation at `1` carries precomposition by a global scalar to the native scalar action. -/
theorem unitHomSectionsAddEquiv_scalar (F : ModuleCat.{w} X)
    (a : globalSectionsRing X) (f : SheafOfModules.unit X.structureSheaf ⟶ F) :
    unitHomSectionsAddEquiv X F (unitScalar X a ≫ f) =
      a • unitHomSectionsAddEquiv X F f := by
  apply Concrete.limit_ext (moduleGlobalSectionsDiagram.{w} X F)
  intro U
  change (limit.π (moduleGlobalSectionsDiagram.{w} X F) U).hom
      (unitHomSectionsEquiv X F (unitScalar X a ≫ f)) = _
  rw [unitHomSectionsEquiv_π]
  change (f.val.app U).hom ((unitScalar X a).val.app U (1 : X.structureSheaf.obj.obj U)) = _
  rw [unitScalar_one]
  calc
    _ = ((globalSectionsRingHom X).app U).hom a •
        (f.val.app U).hom (1 : X.structureSheaf.obj.obj U) := by
      have h := (f.val.app U).hom.map_smul (((globalSectionsRingHom X).app U).hom a)
        (1 : X.structureSheaf.obj.obj U)
      change (f.val.app U).hom ((((globalSectionsRingHom X).app U).hom a) * 1) = _ at h
      exact (congrArg (fun t : X.structureSheaf.obj.obj U ↦ (f.val.app U).hom t)
        (mul_one (((globalSectionsRingHom X).app U).hom a))).symm.trans h
    _ = a • (limit.π (moduleGlobalSectionsDiagram.{w} X F) U).hom
        (unitHomSectionsEquiv X F f) :=
      congrArg (fun x ↦ a • x) (unitHomSectionsEquiv_π X F f U).symm
    _ = _ := ((limit.π (moduleGlobalSectionsDiagram.{w} X F) U).hom.map_smul a
      (unitHomSectionsEquiv X F f)).symm

/-- The unit-Hom/sections comparison as additive functors.  The explicit universe lift
only accommodates the larger universe of module-sheaf morphisms. -/
def unitHomSectionsIso :
    preadditiveCoyoneda.obj (op (SheafOfModules.unit X.structureSheaf)) ≅
      moduleGlobalSectionsFunctor.{w} X ⋙
        forget₂ (_root_.ModuleCat.{w} (globalSectionsRing X)) AddCommGrpCat.{w} ⋙
        AddCommGrpCat.uliftFunctor.{u, w} :=
  NatIso.ofComponents
    (fun F ↦ ((unitHomSectionsAddEquiv X F).trans AddEquiv.ulift.symm).toAddCommGrpIso)
    (fun g ↦ by
      ext f
      apply ULift.down_injective
      exact (unitHomSectionsAddEquiv_naturality X f g))

/-- Cochains from the unit concentrated in degree zero are the ordinary Hom complex.
Compatibility with the differential is the actual `δ_fromSingleMk` computation. -/
def unitHomComplexIso (K : CochainComplex (ModuleCat.{w} X) ℤ) :
    ((preadditiveCoyoneda.obj (op (SheafOfModules.unit X.structureSheaf))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K ≅
      CochainComplex.HomComplex
        ((CochainComplex.singleFunctor (ModuleCat.{w} X) 0).obj
          (SheafOfModules.unit X.structureSheaf)) K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (CochainComplex.HomComplex.Cochain.fromSingleEquiv
      (X := SheafOfModules.unit X.structureSheaf) (K := K)
      (zero_add i)).symm.toAddCommGrpIso)
    (fun i j _ ↦ by
      ext f
      exact (CochainComplex.HomComplex.Cochain.δ_fromSingleMk f
        (zero_add i) j j (zero_add j)))

/-- The full Hom complex, with its differential, is canonically the lifted complex of
module-valued global sections after forgetting scalars. -/
def homComplexSectionsIso (K : CochainComplex (ModuleCat.{w} X) ℤ) :
    CochainComplex.HomComplex
        ((CochainComplex.singleFunctor (ModuleCat.{w} X) 0).obj
          (SheafOfModules.unit X.structureSheaf)) K ≅
      ((moduleGlobalSectionsFunctor.{w} X ⋙
        forget₂ (_root_.ModuleCat.{w} (globalSectionsRing X)) AddCommGrpCat.{w} ⋙
        AddCommGrpCat.uliftFunctor.{u, w}).mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
  (unitHomComplexIso X K).symm ≪≫
    (NatIso.mapHomologicalComplex (unitHomSectionsIso X) (ComplexShape.up ℤ)).app K

/-- The comparison evaluates each single-source cochain at the unit section. -/
@[simp]
theorem homComplexSectionsIso_hom_f_apply
    (K : CochainComplex (ModuleCat.{w} X) ℤ) (n : ℤ)
    (a : CochainComplex.HomComplex.Cochain
      ((CochainComplex.singleFunctor (ModuleCat.{w} X) 0).obj
        (SheafOfModules.unit X.structureSheaf)) K n) :
    ((homComplexSectionsIso X K).hom.f n) a =
      ULift.up (unitHomSectionsAddEquiv X (K.X n)
        (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n) a)) := rfl

/-- On an explicitly represented single-source cochain the comparison is evaluation at `1`.
This formula also applies to degree-zero cocycles representing chain maps. -/
theorem homComplexSectionsIso_fromSingleMk
    (K : CochainComplex (ModuleCat.{w} X) ℤ) (n : ℤ)
    (f : SheafOfModules.unit X.structureSheaf ⟶ K.X n) (U : X.carrierᵒᵖ) :
    (limit.π (moduleGlobalSectionsDiagram.{w} X (K.X n)) U).hom
      ((((homComplexSectionsIso X K).hom.f n)
        (CochainComplex.HomComplex.Cochain.fromSingleMk f (zero_add n))).down) =
      f.val.app U (1 : X.structureSheaf.obj.obj U) := by
  rw [homComplexSectionsIso_hom_f_apply,
    CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
  exact unitHomSectionsEquiv_π X (K.X n) f U

/-- Unit evaluation commutes with postcomposition on the target complex, in every degree. -/
theorem homComplexSectionsIso_naturality
    {I J : CochainComplex (ModuleCat.{w} X) ℤ} (g : I ⟶ J) (n : ℤ)
    (a : CochainComplex.HomComplex.Cochain
      ((CochainComplex.singleFunctor (ModuleCat.{w} X) 0).obj
        (SheafOfModules.unit X.structureSheaf)) I n) :
    unitHomSectionsAddEquiv X (J.X n)
      (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n)
        (a.comp (.ofHom g) (add_zero n))) =
      ((moduleGlobalSectionsFunctor.{w} X).map (g.f n)).hom
        (unitHomSectionsAddEquiv X (I.X n)
          (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n) a)) := by
  obtain ⟨f, rfl⟩ := CochainComplex.HomComplex.Cochain.fromSingleMk_surjective a n (zero_add n)
  rw [← CochainComplex.HomComplex.Cochain.fromSingleMk_postcomp,
    CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk,
    CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
  exact unitHomSectionsAddEquiv_naturality X f (g.f n)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an actual K-injective complex the inverse of localization followed by unit evaluation
computes derived maps from the structure module as ordinary sections-complex cohomology.
The lift only accounts for the universe of sheaf morphisms. -/
def unitDerivedHomSectionsEquiv
    [UnivLE.{max u v, w}] [HasDerivedCategory (ModuleCat.{w} X)]
    (I : CochainComplex (ModuleCat.{w} X) ℤ) [I.IsKInjective] :
    (DerivedCategory.Q.obj
        ((CochainComplex.singleFunctor (ModuleCat.{w} X) 0).obj
          (SheafOfModules.unit X.structureSheaf)) ⟶ DerivedCategory.Q.obj I) ≃+
      (((moduleGlobalSectionsFunctor.{w} X ⋙
        forget₂ (_root_.ModuleCat.{w} (globalSectionsRing X)) AddCommGrpCat.{w} ⋙
        AddCommGrpCat.uliftFunctor.{u, w}).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology 0 :=
  (CochainComplex.Resolution.injectiveHomologyZeroAddEquiv _ I).symm.trans
    (HomologicalComplex.homologyMapIso (homComplexSectionsIso X I) 0).addCommGroupIsoToAddEquiv

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Bijectivity on each actual K-injective model, without resolving an arbitrary object. -/
theorem unitDerivedHomSectionsEquiv_bijective
    [UnivLE.{max u v, w}] [HasDerivedCategory (ModuleCat.{w} X)]
    (I : CochainComplex (ModuleCat.{w} X) ℤ) [I.IsKInjective] :
    Function.Bijective (unitDerivedHomSectionsEquiv X I) :=
  (unitDerivedHomSectionsEquiv X I).bijective

open DerivedCategory HomotopyCategory in
/-- Zero-shift normalization for the actual unit source. This proof uses the
existing localization equivalence and its explicit cocycle construction. -/
theorem unitHomologyZeroAddEquiv_ofHom
    [UnivLE.{max u v, w}] [HasDerivedCategory (ModuleCat.{w} X)]
    (I : CochainComplex (ModuleCat.{w} X) ℤ) [I.IsKInjective]
    (f : (CochainComplex.singleFunctor (ModuleCat.{w} X) 0).obj
      (SheafOfModules.unit X.structureSheaf) ⟶ I) :
    let L := (CochainComplex.singleFunctor (ModuleCat.{w} X) 0).obj
      (SheafOfModules.unit X.structureSheaf)
    CochainComplex.Resolution.injectiveHomologyZeroAddEquiv L I
      ((CochainComplex.HomComplex.homologyAddEquiv L I 0).symm
        (CochainComplex.HomComplex.CohomologyClass.mk
          (CochainComplex.HomComplex.Cocycle.ofHom f))) = DerivedCategory.Q.map f := by
  dsimp only
  let L := (CochainComplex.singleFunctor (ModuleCat.{w} X) 0).obj
    (SheafOfModules.unit X.structureSheaf)
  have hf : CochainComplex.HomComplex.Cocycle.equivHomShift.symm
      (CochainComplex.HomComplex.Cocycle.ofHom f) =
      f ≫ (shiftFunctorZero (CochainComplex (ModuleCat.{w} X) ℤ) ℤ).inv.app I := by
    ext n
    simp [CochainComplex.HomComplex.Cocycle.equivHomShift_symm_apply,
      CochainComplex.HomComplex.Cocycle.homOf,
      CochainComplex.HomComplex.Cochain.rightShift_v]
    rfl
  simp [CochainComplex.Resolution.injectiveHomologyZeroAddEquiv, CochainComplex.Resolution.injectiveHomologyAddEquiv,
    CochainComplex.HomComplex.homologyHomAddEquiv,
    CochainComplex.HomComplex.CohomologyClass.toHom_mk,
    Iso.homCongrAddEquiv_apply, Iso.homCongrAddEquiv_eq_old,
    Iso.homCongr, AddEquiv.trans_apply, hf, Functor.commShiftIso_zero,
    Functor.CommShift.isoZero, Category.assoc,
    ← DerivedCategory.quotientCompQhIso_hom_naturality, ← Functor.map_comp]
  set_option backward.isDefEq.respectTransparency false in
    change (((quotientCompQhIso (ModuleCat.{w} X)).inv.app L ≫
      Qh.map ((quotient (ModuleCat.{w} X) (ComplexShape.up ℤ)).map
        (f ≫ (shiftFunctorZero (CochainComplex (ModuleCat.{w} X) ℤ) ℤ).inv.app I)) ≫
        (quotientCompQhIso (ModuleCat.{w} X)).hom.app (I⟦(0 : ℤ)⟧)) ≫
      Q.map ((shiftFunctorZero (CochainComplex (ModuleCat.{w} X) ℤ) ℤ).hom.app I) ≫
        𝟙 _ ≫ 𝟙 _ ≫ (shiftFunctorZero (DerivedCategory (ModuleCat.{w} X)) ℤ).inv.app (Q.obj I)) ≫
          (shiftFunctorZero (DerivedCategory (ModuleCat.{w} X)) ℤ).hom.app (Q.obj I) = _
  set_option backward.isDefEq.respectTransparency false in
    simp [Category.assoc, DerivedCategory.quotientCompQhIso_hom_naturality_assoc,
      ← Functor.map_comp]


set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The model comparison on a localized chain map is the class of its unit-evaluation
cocycle. Its representative is computed by `homComplexSectionsIso_hom_f_apply`. -/
theorem unitDerivedHomSectionsEquiv_Q_map
    [UnivLE.{max u v, w}] [HasDerivedCategory (ModuleCat.{w} X)]
    (I : CochainComplex (ModuleCat.{w} X) ℤ) [I.IsKInjective]
    (f : (CochainComplex.singleFunctor (ModuleCat.{w} X) 0).obj
      (SheafOfModules.unit X.structureSheaf) ⟶ I) :
    unitDerivedHomSectionsEquiv X I (DerivedCategory.Q.map f) =
      HomologicalComplex.homologyMap (homComplexSectionsIso X I).hom 0
        ((CochainComplex.HomComplex.homologyAddEquiv _ I 0).symm
          (CochainComplex.HomComplex.CohomologyClass.mk
            (CochainComplex.HomComplex.Cocycle.ofHom f))) := by
  rw [← unitHomologyZeroAddEquiv_ofHom X I f]
  simp [unitDerivedHomSectionsEquiv]

/-- The actual morphism of Hom complexes commutes with the sections comparison. -/
theorem homComplexSectionsIso_postcomp
    {I J : CochainComplex (ModuleCat.{w} X) ℤ} (g : I ⟶ J) :
    CategoryTheory.CochainComplex.homComplexPostcomp g ≫ (homComplexSectionsIso X J).hom =
      (homComplexSectionsIso X I).hom ≫
        ((moduleGlobalSectionsFunctor.{w} X ⋙
          forget₂ (_root_.ModuleCat.{w} (globalSectionsRing X)) AddCommGrpCat.{w} ⋙
          AddCommGrpCat.uliftFunctor.{u, w}).mapHomologicalComplex (ComplexShape.up ℤ)).map g := by
  ext n a
  apply ULift.down_injective
  exact homComplexSectionsIso_naturality X g n a

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality in the target on derived Hom, for every derived morphism into the model. -/
theorem unitDerivedHomSectionsEquiv_naturality
    [UnivLE.{max u v, w}] [HasDerivedCategory (ModuleCat.{w} X)]
    {I J : CochainComplex (ModuleCat.{w} X) ℤ} [I.IsKInjective] [J.IsKInjective]
    (g : I ⟶ J)
    (f : DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor (ModuleCat.{w} X) 0).obj
        (SheafOfModules.unit X.structureSheaf)) ⟶ DerivedCategory.Q.obj I) :
    unitDerivedHomSectionsEquiv X J (f ≫ DerivedCategory.Q.map g) =
      HomologicalComplex.homologyMap
        (((moduleGlobalSectionsFunctor.{w} X ⋙
          forget₂ (_root_.ModuleCat.{w} (globalSectionsRing X)) AddCommGrpCat.{w} ⋙
          AddCommGrpCat.uliftFunctor.{u, w}).mapHomologicalComplex (ComplexShape.up ℤ)).map g) 0
        (unitDerivedHomSectionsEquiv X I f) := by
  let L := (CochainComplex.singleFunctor (ModuleCat.{w} X) 0).obj
    (SheafOfModules.unit X.structureSheaf)
  obtain ⟨x, rfl⟩ :=
    (CochainComplex.Resolution.injectiveHomologyZeroAddEquiv L I).surjective f
  obtain ⟨a, rfl⟩ := (CochainComplex.HomComplex.homologyAddEquiv L I 0).symm.surjective x
  obtain ⟨z, rfl⟩ := CochainComplex.HomComplex.CohomologyClass.mk_surjective a
  obtain ⟨f, rfl⟩ := (CochainComplex.HomComplex.Cocycle.equivHom L I).surjective z
  simp only [CochainComplex.HomComplex.Cocycle.equivHom_apply]
  rw [unitHomologyZeroAddEquiv_ofHom X I f, ← Functor.map_comp,
    unitDerivedHomSectionsEquiv_Q_map, unitDerivedHomSectionsEquiv_Q_map]
  have hclass :
      HomologicalComplex.homologyMap
        (CategoryTheory.CochainComplex.homComplexPostcomp (N := L) g) 0
        ((CochainComplex.HomComplex.homologyAddEquiv L I 0).symm
          (CochainComplex.HomComplex.CohomologyClass.mk
            (CochainComplex.HomComplex.Cocycle.ofHom f))) =
      (CochainComplex.HomComplex.homologyAddEquiv L J 0).symm
        (CochainComplex.HomComplex.CohomologyClass.mk
          (CochainComplex.HomComplex.Cocycle.ofHom (f ≫ g))) := by
    let hI := CochainComplex.HomComplex.leftHomologyData L I 0
    let hJ := CochainComplex.HomComplex.leftHomologyData L J 0
    let φ := (HomologicalComplex.shortComplexFunctor _ _ 0).map
      (CategoryTheory.CochainComplex.homComplexPostcomp (N := L) g)
    let c : hI.K ⟶ hJ.K :=
      AddCommGrpCat.ofHom
        { toFun := fun z ↦ z.postcomp g
          map_zero' := by ext p q hpq; simp
          map_add' := by intro x y; ext p q hpq; simp }
    have hc : hI.cyclesIso.inv ≫ ShortComplex.cyclesMap φ = c ≫ hJ.cyclesIso.inv := by
      apply (cancel_mono ((CochainComplex.HomComplex L J).sc 0).iCycles).mp
      rw [Category.assoc, ShortComplex.cyclesMap_i,
        hI.cyclesIso_inv_comp_iCycles_assoc, Category.assoc,
        hJ.cyclesIso_inv_comp_iCycles]
      ext z
      rfl
    have h : hI.π ≫ hI.homologyIso.inv ≫ ShortComplex.homologyMap φ =
        c ≫ hJ.π ≫ hJ.homologyIso.inv := by
      rw [← Category.assoc, hI.π_comp_homologyIso_inv]
      rw [Category.assoc, ShortComplex.homologyπ_naturality, ← Category.assoc, hc]
      rw [Category.assoc, ← hJ.π_comp_homologyIso_inv]
    have hz : (CochainComplex.HomComplex.Cocycle.ofHom f).postcomp g =
        CochainComplex.HomComplex.Cocycle.ofHom (f ≫ g) := by
      ext p
      simp
    have h' := ConcreteCategory.congr_hom h
      (CochainComplex.HomComplex.Cocycle.ofHom f)
    change HomologicalComplex.homologyMap
        (CategoryTheory.CochainComplex.homComplexPostcomp (N := L) g) 0
        ((CochainComplex.HomComplex.homologyAddEquiv L I 0).symm
          (CochainComplex.HomComplex.CohomologyClass.mk
            (CochainComplex.HomComplex.Cocycle.ofHom f))) =
      (CochainComplex.HomComplex.homologyAddEquiv L J 0).symm
        (CochainComplex.HomComplex.CohomologyClass.mk
          ((CochainComplex.HomComplex.Cocycle.ofHom f).postcomp g)) at h'
    simpa only [hz] using h'
  rw [← hclass]
  simpa only [HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply] using
    (ConcreteCategory.congr_hom
      (congrArg (fun t ↦ HomologicalComplex.homologyMap t 0)
        (homComplexSectionsIso_postcomp X g))
        ((CochainComplex.HomComplex.homologyAddEquiv L I 0).symm
          (CochainComplex.HomComplex.CohomologyClass.mk
            (CochainComplex.HomComplex.Cocycle.ofHom f))))

end RingedSite.Hom.ModuleSections

namespace RingedSite.Hom.ModuleSections

open CategoryTheory.Limits Opposite

universe e

set_option backward.isDefEq.respectTransparency false in
/-- Compute Ext using the unit-Hom resolution for any supplied abelian structure.
Uniqueness of preadditivity on a category with biproducts identifies it with the
native module-sheaf addition before applying the resolution computation. -/
def extUnitHomResolutionEquivOfAbelian (X : RingedSite.{u, v, w})
    [hA : Abelian (RingedSite.ModuleCat.{w} X)] [HasExt.{e} (RingedSite.ModuleCat.{w} X)]
    (F : RingedSite.ModuleCat.{w} X) (I : InjectiveResolution F) (p : ℕ) :
    Ext.{e} (SheafOfModules.unit X.structureSheaf) F p ≃+
      (((preadditiveCoyoneda.obj (op (SheafOfModules.unit X.structureSheaf))).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I.cocomplex).homology p := by
  cases hA
  rename_i P hM hE hProd hK hC hExt
  letI := hProd
  letI : HasBinaryBiproducts (RingedSite.ModuleCat.{w} X) :=
    HasBinaryBiproducts.of_hasBinaryProducts
  have hP : P = SheafOfModules.instPreadditive X.structureSheaf := Subsingleton.elim _ _
  subst P
  letI : Abelian (RingedSite.ModuleCat.{w} X) :=
    @Abelian.mk _ _ (SheafOfModules.instPreadditive X.structureSheaf) hM hE hProd hK hC
  exact (I.extAddEquivCohomologyClass (X := SheafOfModules.unit X.structureSheaf)).trans
    (((CochainComplex.HomComplex.homologyAddEquiv _ I.cochainComplex (p : ℤ)).symm.trans
      (HomologicalComplex.homologyMapIso
        (unitHomComplexIso X I.cochainComplex).symm
        (p : ℤ)).addCommGroupIsoToAddEquiv).trans
      (I.mapCochainHomologyIso
        (preadditiveCoyoneda.obj (op (SheafOfModules.unit X.structureSheaf)))
        p).addCommGroupIsoToAddEquiv)

set_option backward.isDefEq.respectTransparency false in
/-- Compute Ext from the unit by the actual nonnegative unit-Hom complex of a
specified injective resolution. The Ext universe and the universe of local ring
sections are independent of the site universe. In particular, this construction
requires no `UnivLE` from the site to the ring universe. -/
def extUnitHomResolutionEquiv (X : RingedSite.{u, v, w})
    [HasSheafify X.siteTopology AddCommGrpCat.{w}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasExt.{e} (ModuleCat.{w} X)]
    (F : ModuleCat.{w} X) (I : InjectiveResolution F) (p : ℕ) :
    Abelian.Ext.{e} (SheafOfModules.unit X.structureSheaf) F p ≃+
      (((preadditiveCoyoneda.obj (op (SheafOfModules.unit X.structureSheaf))).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I.cocomplex).homology p :=
  extUnitHomResolutionEquivOfAbelian X F I p

@[simp]
theorem extUnitHomResolutionEquiv_left_inv (X : RingedSite.{u, v, w})
    [HasSheafify X.siteTopology AddCommGrpCat.{w}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasExt.{e} (ModuleCat.{w} X)]
    (F : ModuleCat.{w} X) (I : InjectiveResolution F) (p : ℕ)
    (x : Abelian.Ext.{e} (SheafOfModules.unit X.structureSheaf) F p) :
    (extUnitHomResolutionEquiv X F I p).symm (extUnitHomResolutionEquiv X F I p x) = x :=
  (extUnitHomResolutionEquiv X F I p).symm_apply_apply x

@[simp]
theorem extUnitHomResolutionEquiv_right_inv (X : RingedSite.{u, v, w})
    [HasSheafify X.siteTopology AddCommGrpCat.{w}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasExt.{e} (ModuleCat.{w} X)]
    (F : ModuleCat.{w} X) (I : InjectiveResolution F) (p : ℕ)
    (x : (((preadditiveCoyoneda.obj (op (SheafOfModules.unit X.structureSheaf))).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex).homology p) :
    extUnitHomResolutionEquiv X F I p ((extUnitHomResolutionEquiv X F I p).symm x) = x :=
  (extUnitHomResolutionEquiv X F I p).apply_symm_apply x

end RingedSite.Hom.ModuleSections

namespace SheafOfModules.Cohomology

open CategoryTheory CategoryTheory.Abelian Opposite

universe uC vC wR eM eS

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}

set_option backward.isDefEq.respectTransparency false in
/-- The integer unit map is sheafification of the actual local maps `n ↦ n • 1`.
It does not form a limit of rings over the site and therefore needs no universe
inequality between the site and the ring coefficients. -/
def integerToUnitUnderlyingOnSite [HasWeakSheafify J AddCommGrpCat.{wR}]
    (R : Sheaf J RingCat.{wR}) :
    constantIntegerSheaf J ⟶ (SheafOfModules.toSheaf R).obj (SheafOfModules.unit R) := by
  let η : (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{wR} ℤ)) ⟶
      ((SheafOfModules.toSheaf R).obj (SheafOfModules.unit R)).obj :=
    { app := fun U ↦ AddCommGrpCat.ofHom
        (((Int.castRingHom (R.obj.obj U)).toAddMonoidHom).comp
          (AddEquiv.ulift : ULift.{wR} ℤ ≃+ ℤ).toAddMonoidHom)
      naturality := by
        intro U V f
        ext n
        change (Int.castRingHom (R.obj.obj V)) n.down =
          (R.obj.map f) ((Int.castRingHom (R.obj.obj U)) n.down)
        simp }
  exact ((sheafificationAdjunction J AddCommGrpCat.{wR}).homEquiv _ _).symm η

set_option backward.isDefEq.respectTransparency false in
/-- Before sheafification, the integer unit is the local map `n ↦ n • 1`. -/
@[simp]
theorem integerToUnitUnderlyingOnSite_app
    [HasWeakSheafify J AddCommGrpCat.{wR}]
    (R : Sheaf J RingCat.{wR}) (U : Cᵒᵖ) (n : ULift.{wR} ℤ) :
    (((sheafificationAdjunction J AddCommGrpCat.{wR}).homEquiv _ _
      (integerToUnitUnderlyingOnSite R)).app U).hom n =
        n.down • (1 : R.obj.obj U) := by
  dsimp only [integerToUnitUnderlyingOnSite]
  erw [Equiv.apply_symm_apply]
  change (Int.castRingHom (R.obj.obj U)) n.down = _
  simp [zsmul_eq_mul]

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting a unit-module morphism and precomposing with the integer unit
recovers exactly its compatible family of values on `1`. -/
theorem integerHomSectionsEquivOnSite_comp_unit
    [HasWeakSheafify J AddCommGrpCat.{wR}]
    (R : Sheaf J RingCat.{wR}) (F : SheafOfModules.{wR} R)
    (f : SheafOfModules.unit R ⟶ F) :
    integerHomSectionsEquivOnSite R F
        (integerToUnitUnderlyingOnSite R ≫ (SheafOfModules.toSheaf R).map f) =
      F.unitHomEquiv f := by
  apply PresheafOfModules.sections_ext
  intro U
  change (((sheafificationAdjunction J AddCommGrpCat.{wR}).homEquiv _ _
    (integerToUnitUnderlyingOnSite R ≫ (SheafOfModules.toSheaf R).map f)).app U).hom
      (ULift.up (1 : ℤ)) = _
  rw [Adjunction.homEquiv_naturality_right]
  dsimp only [integerToUnitUnderlyingOnSite]
  erw [Equiv.apply_symm_apply]
  change (f.val.app U).hom ((Int.castRingHom (R.obj.obj U)) (1 : ℤ)) =
    (f.val.app U).hom (1 : R.obj.obj U)
  simp

/-- The degree-zero unit-Hom comparison with the integer sheaf, with explicit
inverse given by local evaluation on `1` followed by the unit-module universal property. -/
def unitHomIntegerEquivOnSite [HasWeakSheafify J AddCommGrpCat.{wR}]
    (R : Sheaf J RingCat.{wR}) (F : SheafOfModules.{wR} R) :
    (SheafOfModules.unit R ⟶ F) ≃
      (constantIntegerSheaf J ⟶ (SheafOfModules.toSheaf R).obj F) :=
  F.unitHomEquiv.trans (integerHomSectionsEquivOnSite R F).symm

@[simp]
theorem unitHomIntegerEquivOnSite_apply [HasWeakSheafify J AddCommGrpCat.{wR}]
    (R : Sheaf J RingCat.{wR}) (F : SheafOfModules.{wR} R)
    (f : SheafOfModules.unit R ⟶ F) :
    unitHomIntegerEquivOnSite R F f =
      integerToUnitUnderlyingOnSite R ≫ (SheafOfModules.toSheaf R).map f := by
  apply (integerHomSectionsEquivOnSite R F).injective
  exact ((integerHomSectionsEquivOnSite R F).apply_symm_apply (F.unitHomEquiv f)).trans
    (integerHomSectionsEquivOnSite_comp_unit R F f).symm

/-- The integer-sheaf comparison commutes with every coefficient-module map. -/
@[reassoc]
theorem unitHomIntegerEquivOnSite_naturality [HasWeakSheafify J AddCommGrpCat.{wR}]
    (R : Sheaf J RingCat.{wR}) {F G : SheafOfModules.{wR} R}
    (f : SheafOfModules.unit R ⟶ F) (g : F ⟶ G) :
    unitHomIntegerEquivOnSite R G (f ≫ g) =
      unitHomIntegerEquivOnSite R F f ≫ (SheafOfModules.toSheaf R).map g := by
  simp [unitHomIntegerEquivOnSite_apply, Functor.map_comp, Category.assoc]

open CategoryTheory.Limits in
/-- A proved finite-colimit certificate for the actual forgetful functor.
Module sheafification commutes with additive sheafification, and the counit is
invertible by the proved fully faithful inclusion of module sheaves. -/
theorem toSheafFiniteColimitsOnSite
    [HasWeakSheafify J AddCommGrpCat.{wR}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{wR}]
    (R : Sheaf J RingCat.{wR}) : PreservesFiniteColimits (SheafOfModules.toSheaf.{wR} R) := by
  let L := PresheafOfModules.sheafification.{wR} (𝟙 R.obj)
  let adj := PresheafOfModules.sheafificationAdjunction.{wR} (𝟙 R.obj)
  letI : PreservesFiniteColimits (L ⋙ SheafOfModules.toSheaf.{wR} R) :=
    preservesFiniteColimits_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf.{wR} (𝟙 R.obj)).symm
  constructor
  intro K _ _
  constructor
  intro F
  let hc := colimit.isColimit (F ⋙ SheafOfModules.forget R)
  letI : PreservesColimit ((F ⋙ SheafOfModules.forget R) ⋙ L)
      (SheafOfModules.toSheaf.{wR} R) :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves L hc)
      (isColimitOfPreserves (L ⋙ SheafOfModules.toSheaf.{wR} R) hc)
  let e : F ≅ (F ⋙ SheafOfModules.forget R) ⋙ L :=
    Functor.isoWhiskerLeft F (asIso adj.counit).symm
  exact preservesColimit_of_iso_diagram (SheafOfModules.toSheaf.{wR} R) e.symm

/-- Forget module structure on an Ext class and precompose with the specified
integer unit map. This all-degree comparison allows the coefficient universe,
module-Ext universe and additive-sheaf-Ext universe to be independent. -/
def underlyingExtComparisonOnSite
    [HasWeakSheafify J AddCommGrpCat.{wR}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{wR}]
    [HasSheafify J AddCommGrpCat.{wR}]
    (R : Sheaf J RingCat.{wR})
    [HasExt.{eM} (SheafOfModules.{wR} R)]
    [HasExt.{eS} (Sheaf J AddCommGrpCat.{wR})]
    (F : SheafOfModules.{wR} R) (p : ℕ) :
    Ext.{eM} (SheafOfModules.unit R) F p →+
      (((SheafOfModules.toSheaf.{wR} R).obj F).H p) := by
  letI : CategoryTheory.Limits.PreservesFiniteColimits (SheafOfModules.toSheaf.{wR} R) :=
    toSheafFiniteColimitsOnSite R
  let map : Ext.{eM} (SheafOfModules.unit R) F p →+
      Ext.{eS} ((SheafOfModules.toSheaf.{wR} R).obj (SheafOfModules.unit R))
        ((SheafOfModules.toSheaf.{wR} R).obj F) p :=
    (SheafOfModules.toSheaf.{wR} R).mapExtAddHom (SheafOfModules.unit R) F p
  let pre := (Ext.mk₀ (integerToUnitUnderlyingOnSite R)).precomp
    ((SheafOfModules.toSheaf.{wR} R).obj F) (zero_add p)
  exact pre.comp map

/-- The zero-degree comparison sends a unit-module map to its forgotten map
precomposed with the integer unit. -/
@[simp]
theorem underlyingExtComparisonOnSite_mk₀
    [HasWeakSheafify J AddCommGrpCat.{wR}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{wR}]
    [HasSheafify J AddCommGrpCat.{wR}]
    (R : Sheaf J RingCat.{wR})
    [HasExt.{eM} (SheafOfModules.{wR} R)]
    [HasExt.{eS} (Sheaf J AddCommGrpCat.{wR})]
    (F : SheafOfModules.{wR} R) (f : SheafOfModules.unit R ⟶ F) :
    underlyingExtComparisonOnSite R F 0 (Ext.mk₀ f) =
      Ext.mk₀ (integerToUnitUnderlyingOnSite R ≫ (SheafOfModules.toSheaf R).map f) := by
  letI := toSheafFiniteColimitsOnSite R
  change (Ext.mk₀ (integerToUnitUnderlyingOnSite R)).comp
    ((Ext.mk₀ f).mapExactFunctor (SheafOfModules.toSheaf R)) (zero_add 0) = _
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]

/-- In degree zero the native Ext comparison has a concrete inverse: pass from
Ext to Hom, evaluate the integer-sheaf morphism on local `1`, and extend the
resulting section linearly from the unit module. -/
def underlyingExtZeroEquivOnSite
    [HasWeakSheafify J AddCommGrpCat.{wR}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{wR}]
    [HasSheafify J AddCommGrpCat.{wR}]
    (R : Sheaf J RingCat.{wR})
    [HasExt.{eM} (SheafOfModules.{wR} R)]
    [HasExt.{eS} (Sheaf J AddCommGrpCat.{wR})]
    (F : SheafOfModules.{wR} R) :
    Ext.{eM} (SheafOfModules.unit R) F 0 ≃
      (((SheafOfModules.toSheaf.{wR} R).obj F).H 0) :=
  Ext.homEquiv₀.trans ((unitHomIntegerEquivOnSite R F).trans Ext.homEquiv₀.symm)

@[simp]
theorem underlyingExtZeroEquivOnSite_apply
    [HasWeakSheafify J AddCommGrpCat.{wR}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{wR}]
    [HasSheafify J AddCommGrpCat.{wR}]
    (R : Sheaf J RingCat.{wR})
    [HasExt.{eM} (SheafOfModules.{wR} R)]
    [HasExt.{eS} (Sheaf J AddCommGrpCat.{wR})]
    (F : SheafOfModules.{wR} R)
    (x : Ext.{eM} (SheafOfModules.unit R) F 0) :
    underlyingExtZeroEquivOnSite R F x = underlyingExtComparisonOnSite R F 0 x := by
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective (SheafOfModules.unit R) F).surjective x
  letI := toSheafFiniteColimitsOnSite R
  have hf : Ext.homEquiv₀ (Ext.mk₀ f) = f := Ext.homEquiv₀.apply_symm_apply f
  simp [underlyingExtZeroEquivOnSite, underlyingExtComparisonOnSite,
    Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, hf]

/-- The explicit degree-zero inverse also respects addition, since its forward
map is the native additive comparison. -/
def underlyingExtZeroAddEquivOnSite
    [HasWeakSheafify J AddCommGrpCat.{wR}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{wR}]
    [HasSheafify J AddCommGrpCat.{wR}]
    (R : Sheaf J RingCat.{wR})
    [HasExt.{eM} (SheafOfModules.{wR} R)]
    [HasExt.{eS} (Sheaf J AddCommGrpCat.{wR})]
    (F : SheafOfModules.{wR} R) :
    Ext.{eM} (SheafOfModules.unit R) F 0 ≃+
      (((SheafOfModules.toSheaf.{wR} R).obj F).H 0) where
  toEquiv := underlyingExtZeroEquivOnSite R F
  map_add' x y := by
    change underlyingExtZeroEquivOnSite R F (x + y) =
      underlyingExtZeroEquivOnSite R F x + underlyingExtZeroEquivOnSite R F y
    rw [underlyingExtZeroEquivOnSite_apply, underlyingExtZeroEquivOnSite_apply,
      underlyingExtZeroEquivOnSite_apply]
    exact (underlyingExtComparisonOnSite R F 0).map_add x y

end SheafOfModules.Cohomology

namespace RingedSite.Hom.ModuleSections

open CategoryTheory CategoryTheory.Abelian Opposite

universe eM eS

/-- From actual unit-Hom resolution homology to native additive-sheaf cohomology.
The forward formula is Ext computation, exact forgetting, and precomposition
with the integer unit. No invertibility assertion is used to obtain this map. -/
def unitHomResolutionUnderlyingComparison (X : RingedSite.{u, v, w})
    [HasWeakSheafify X.siteTopology AddCommGrpCat.{w}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify X.siteTopology AddCommGrpCat.{w}]
    [HasExt.{eM} (ModuleCat.{w} X)]
    [HasExt.{eS} (Sheaf X.siteTopology AddCommGrpCat.{w})]
    (F : ModuleCat.{w} X) (I : InjectiveResolution F) (p : ℕ) :
    ((((preadditiveCoyoneda.obj (op (SheafOfModules.unit X.structureSheaf))).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex).homology p) →+
      (((SheafOfModules.toSheaf X.structureSheaf).obj F).H p) :=
  (SheafOfModules.Cohomology.underlyingExtComparisonOnSite X.structureSheaf F p).comp
    (extUnitHomResolutionEquiv X F I p).symm.toAddMonoidHom

@[simp]
theorem unitHomResolutionUnderlyingComparison_apply (X : RingedSite.{u, v, w})
    [HasWeakSheafify X.siteTopology AddCommGrpCat.{w}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify X.siteTopology AddCommGrpCat.{w}]
    [HasExt.{eM} (ModuleCat.{w} X)]
    [HasExt.{eS} (Sheaf X.siteTopology AddCommGrpCat.{w})]
    (F : ModuleCat.{w} X) (I : InjectiveResolution F) (p : ℕ)
    (x : Ext.{eM} (SheafOfModules.unit X.structureSheaf) F p) :
    (unitHomResolutionUnderlyingComparison X F I p)
        (extUnitHomResolutionEquiv X F I p x) =
      (SheafOfModules.Cohomology.underlyingExtComparisonOnSite X.structureSheaf F p) x := by
  change (SheafOfModules.Cohomology.underlyingExtComparisonOnSite X.structureSheaf F p)
    ((extUnitHomResolutionEquiv X F I p).symm (extUnitHomResolutionEquiv X F I p x)) = _
  rw [AddEquiv.symm_apply_apply]

end RingedSite.Hom.ModuleSections

namespace RingedSite.Hom.ModuleSections

open CategoryTheory.Limits Opposite

variable (X : RingedSite.{u, v, w})
    [HasWeakSheafify X.siteTopology AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor X.siteTopology AddCommGrpCat.{w}]

/-- Additive global sections as their actual compatible local sections. This uses
only the global-sections cone, so no universe bound on the site's objects occurs. -/
def additiveSectionsEquivOnSite (F : ModuleCat.{w} X) :
    (moduleGlobalSectionsAdditiveFunctor.{w} X).obj F ≃ F.sections :=
  Types.isLimitEquivSections
    (isLimitOfPreserves (forget AddCommGrpCat.{w})
      (Sheaf.isLimitConeΓ ((SheafOfModules.toSheaf X.structureSheaf).obj F)))

/-- Unit evaluation and the limiting cone identify unit-Hom with actual additive
sections, independently of any module-valued global-sections ring construction. -/
def unitHomAdditiveSectionsEquivOnSite (F : ModuleCat.{w} X) :
    (SheafOfModules.unit X.structureSheaf ⟶ F) ≃
      (moduleGlobalSectionsAdditiveFunctor.{w} X).obj F :=
  F.unitHomEquiv.trans (additiveSectionsEquivOnSite X F).symm

@[simp]
theorem unitHomAdditiveSectionsEquivOnSite_π (F : ModuleCat.{w} X)
    (f : SheafOfModules.unit X.structureSheaf ⟶ F) (U : X.carrierᵒᵖ) :
    (Sheaf.ΓRes ((SheafOfModules.toSheaf X.structureSheaf).obj F) U).hom
        (unitHomAdditiveSectionsEquivOnSite X F f) =
      f.val.app U (1 : X.structureSheaf.obj.obj U) :=
  Types.isLimitEquivSections_symm_apply
    (isLimitOfPreserves (forget AddCommGrpCat.{w})
      (Sheaf.isLimitConeΓ ((SheafOfModules.toSheaf X.structureSheaf).obj F)))
    (F.unitHomEquiv f) U

@[simp]
theorem unitHomAdditiveSectionsEquivOnSite_symm_π (F : ModuleCat.{w} X)
    (x : (moduleGlobalSectionsAdditiveFunctor.{w} X).obj F) (U : X.carrierᵒᵖ) :
    ((unitHomAdditiveSectionsEquivOnSite X F).symm x).val.app U
        (1 : X.structureSheaf.obj.obj U) =
      (Sheaf.ΓRes ((SheafOfModules.toSheaf X.structureSheaf).obj F) U).hom x :=
  congrArg (fun s ↦ s.val U)
    (F.unitHomEquiv.apply_symm_apply (additiveSectionsEquivOnSite X F x))

/-- The unit-evaluation equivalence preserves addition in both directions. -/
def unitHomAdditiveSectionsAddEquivOnSite (F : ModuleCat.{w} X) :
    (SheafOfModules.unit X.structureSheaf ⟶ F) ≃+
      (moduleGlobalSectionsAdditiveFunctor.{w} X).obj F :=
  AddEquiv.symm
    { toEquiv := (unitHomAdditiveSectionsEquivOnSite X F).symm
      map_add' x y := by
        apply F.unitHomEquiv.injective
        apply PresheafOfModules.sections_ext
        intro U
        change ((unitHomAdditiveSectionsEquivOnSite X F).symm (x + y)).val.app U
            (1 : X.structureSheaf.obj.obj U) =
          ((unitHomAdditiveSectionsEquivOnSite X F).symm x).val.app U
              (1 : X.structureSheaf.obj.obj U) +
            ((unitHomAdditiveSectionsEquivOnSite X F).symm y).val.app U
              (1 : X.structureSheaf.obj.obj U)
        rw [unitHomAdditiveSectionsEquivOnSite_symm_π,
          unitHomAdditiveSectionsEquivOnSite_symm_π,
          unitHomAdditiveSectionsEquivOnSite_symm_π]
        exact (Sheaf.ΓRes ((SheafOfModules.toSheaf X.structureSheaf).obj F) U).hom.map_add x y }

theorem unitHomAdditiveSectionsAddEquivOnSite_naturality {F G : ModuleCat.{w} X}
    (f : SheafOfModules.unit X.structureSheaf ⟶ F) (g : F ⟶ G) :
    unitHomAdditiveSectionsAddEquivOnSite X G (f ≫ g) =
      (moduleGlobalSectionsAdditiveFunctor.{w} X).map g
        (unitHomAdditiveSectionsAddEquivOnSite X F f) := by
  apply (additiveSectionsEquivOnSite X G).injective
  apply PresheafOfModules.sections_ext
  intro U
  change (Sheaf.ΓRes ((SheafOfModules.toSheaf X.structureSheaf).obj G) U).hom
    (unitHomAdditiveSectionsEquivOnSite X G (f ≫ g)) = _
  rw [unitHomAdditiveSectionsEquivOnSite_π]
  have h := ConcreteCategory.congr_hom
    (Sheaf.ΓRes_naturality ((SheafOfModules.toSheaf X.structureSheaf).map g) U)
    (unitHomAdditiveSectionsEquivOnSite X F f)
  change _ = _ at h
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    unitHomAdditiveSectionsEquivOnSite_π] at h
  exact h.symm

/-- Unit-Hom and actual additive global sections as additive functors, with an
explicit lift only to accommodate the universe of sheaf morphisms. -/
def unitHomAdditiveSectionsIsoOnSite :
    preadditiveCoyoneda.obj (op (SheafOfModules.unit X.structureSheaf)) ≅
      moduleGlobalSectionsAdditiveFunctor.{w} X ⋙ AddCommGrpCat.uliftFunctor.{u, w} :=
  NatIso.ofComponents
    (fun F ↦ ((unitHomAdditiveSectionsAddEquivOnSite X F).trans
      AddEquiv.ulift.symm).toAddCommGrpIso)
    (fun g ↦ by
      ext f
      apply ULift.down_injective
      exact unitHomAdditiveSectionsAddEquivOnSite_naturality X f g)

universe e

/-- Ext is the homology of the actual additive sections complex of the resolution.
The lift is explicit and independent of the Ext universe, and no site-to-coefficient
universe inequality or unproved derived-comparison witness is used. -/
def extAdditiveSectionsResolutionEquivOnSite
    [HasSheafify X.siteTopology AddCommGrpCat.{w}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasExt.{e} (ModuleCat.{w} X)]
    (F : ModuleCat.{w} X) (I : InjectiveResolution F) (p : ℕ) :
    Abelian.Ext.{e} (SheafOfModules.unit X.structureSheaf) F p ≃+
      (((moduleGlobalSectionsAdditiveFunctor.{w} X ⋙
        AddCommGrpCat.uliftFunctor.{u, w}).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj I.cocomplex).homology p :=
  (extUnitHomResolutionEquiv X F I p).trans
    (HomologicalComplex.homologyMapIso
      ((NatIso.mapHomologicalComplex (unitHomAdditiveSectionsIsoOnSite X)
        (ComplexShape.up ℕ)).app I.cocomplex) p).addCommGroupIsoToAddEquiv

end RingedSite.Hom.ModuleSections

namespace RingedSite.Hom.ModuleSections

open CategoryTheory.Limits Opposite

universe e

/-- Ext from the unit computes actual additive sections homology in every degree,
without a coefficient-universe bound on the site. The final step removes the
explicit universe lift through the proved homology comparison for `uliftFunctor`. -/
def extSectionsResolutionEquivOfAbelian (X : RingedSite.{u, v, w})
    [Abelian (ModuleCat.{w} X)] [HasExt.{e} (ModuleCat.{w} X)]
    [HasWeakSheafify X.siteTopology AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor X.siteTopology AddCommGrpCat.{w}]
    (F : ModuleCat.{w} X) (I : InjectiveResolution F) (p : ℕ) :
    Ext.{e} (SheafOfModules.unit X.structureSheaf) F p ≃+
      (((moduleGlobalSectionsAdditiveFunctor.{w} X).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I.cocomplex).homology p := by
  let G := moduleGlobalSectionsAdditiveFunctor.{w} X
  let V := AddCommGrpCat.uliftFunctor.{u, w}
  let K := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let e₁ := (NatIso.mapHomologicalComplex (unitHomAdditiveSectionsIsoOnSite X)
    (ComplexShape.up ℕ)).app I.cocomplex
  let e₂ := (Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ V))
    (ComplexShape.up ℕ)).app I.cocomplex
  exact (extUnitHomResolutionEquivOfAbelian X F I p).trans
    ((HomologicalComplex.homologyMapIso (e₁ ≪≫ e₂.symm) p ≪≫
      (K.sc p).mapHomologyIso V).addCommGroupIsoToAddEquiv.trans AddEquiv.ulift)

end RingedSite.Hom.ModuleSections

namespace RingedSite.Hom

variable (X : RingedSite.{u, v, w}) [Abelian (ModuleCat.{w} X)]
variable [HasExt (ModuleCat.{w} X)]

/-- Degree-`p` global cohomology as a functor on `𝒪_X`-modules. -/
@[stacks 03FD "module global-cohomology functor"]
abbrev moduleGlobalCohomologyFunctor (p : ℕ) :
    ModuleCat.{w} X ⥤ AddCommGrpCat.{w} :=
  Abelian.extFunctorObj (SheafOfModules.unit X.structureSheaf) p

/-- Degree-`p` global cohomology of an `𝒪_X`-module. -/
@[stacks 03FD "module global cohomology"]
abbrev moduleGlobalCohomology (ℱ : ModuleCat.{w} X) (p : ℕ) :
    AddCommGrpCat.{w} :=
  (moduleGlobalCohomologyFunctor (X := X) p).obj ℱ

/-- The map on module global cohomology induced by a module morphism. -/
@[stacks 03FD "module global-cohomology naturality"]
abbrev moduleGlobalCohomologyMap {ℱ 𝒢 : ModuleCat.{w} X}
    (φ : ℱ ⟶ 𝒢) (p : ℕ) :
    moduleGlobalCohomology (X := X) ℱ p ⟶
      moduleGlobalCohomology (X := X) 𝒢 p :=
  (moduleGlobalCohomologyFunctor (X := X) p).map φ

variable [HasWeakSheafify X.siteTopology AddCommGrpCat.{w}]
variable [HasGlobalSectionsFunctor X.siteTopology AddCommGrpCat.{w}]
variable [HasInjectiveResolutions (ModuleCat.{w} X)]

/-- A chosen injective resolution computes module global cohomology by applying additive global
sections and taking homology. -/
@[stacks 071H "module cohomology from an injective resolution"]
theorem moduleGlobalCohomology_isomorphic_homology_of_injectiveResolution
    (ℱ : ModuleCat.{w} X) (I : InjectiveResolution ℱ) (p : ℕ) :
    IsIsomorphic (moduleGlobalCohomology (X := X) ℱ p)
      ((HomologicalComplex.homologyFunctor AddCommGrpCat.{w}
        (ComplexShape.up ℕ) p).obj
          (((moduleGlobalSectionsAdditiveFunctor.{w} X).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj I.cocomplex)) :=
  ⟨(ModuleSections.extSectionsResolutionEquivOfAbelian X ℱ I p).toAddCommGrpIso⟩

end RingedSite.Hom

namespace RingedSite.Hom

variable (X : RingedSite.{u, v, w}) [UnivLE.{max u v, w}]
variable [HasExt (ModuleCat.{w} X)]

/-- Ext from the unit module is computed by actual cohomology classes of the Hom complex
of an injective resolution.  This supplies both directions for the Ext model, without choosing
an isomorphism from `IsIsomorphic`.  Identifying this Hom complex with the sections complex is
a separate comparison. -/
def moduleGlobalCohomologyEquivCohomologyClass
    (ℱ : ModuleCat.{w} X) (I : InjectiveResolution ℱ) (p : ℕ) :
    moduleGlobalCohomology (X := X) ℱ p ≃+
      CochainComplex.HomComplex.CohomologyClass
        ((CochainComplex.singleFunctor (ModuleCat.{w} X) 0).obj
          (SheafOfModules.unit X.structureSheaf)) I.cochainComplex p :=
  I.extAddEquivCohomologyClass

-- Derive object-universe smallness from the stated object-and-morphism-universe bound.
local instance moduleCohomologyObjectUniverseBound : UnivLE.{u, w} :=
  @UnivLE.trans.{u, max u v, w} univLE_max inferInstance

/-- Global scalars act on Ext by precomposition with right multiplication on the unit.
This construction is independent of any choice of injective resolution. -/
instance moduleGlobalCohomologyModule (F : ModuleCat.{w} X) (p : ℕ) :
    Module (globalSectionsRing X) (moduleGlobalCohomology (X := X) F p) where
  smul a e := (Abelian.Ext.mk₀ (ModuleSections.unitScalar X a)).comp e (zero_add p)
  one_smul e := by
    change (Abelian.Ext.mk₀ (ModuleSections.unitScalar X 1)).comp e (zero_add p) = e
    rw [ModuleSections.unitScalar_unit]
    exact Abelian.Ext.mk₀_id_comp e
  mul_smul a b e := by
    change (Abelian.Ext.mk₀ (ModuleSections.unitScalar X (a * b))).comp e (zero_add p) =
      (Abelian.Ext.mk₀ (ModuleSections.unitScalar X a)).comp
        ((Abelian.Ext.mk₀ (ModuleSections.unitScalar X b)).comp e (zero_add p)) (zero_add p)
    exact (congrArg (fun f ↦ (Abelian.Ext.mk₀ f).comp e (zero_add p))
      (ModuleSections.unitScalar_mul X a b)).trans
        (Abelian.Ext.mk₀_comp_mk₀_assoc _ _ e).symm
  smul_zero a := Abelian.Ext.comp_zero _ _ _ _ _
  smul_add a e f := Abelian.Ext.comp_add _ _ _ _
  add_smul a b e := by
    change (Abelian.Ext.mk₀ (ModuleSections.unitScalar X (a + b))).comp e (zero_add p) =
      (Abelian.Ext.mk₀ (ModuleSections.unitScalar X a)).comp e (zero_add p) +
        (Abelian.Ext.mk₀ (ModuleSections.unitScalar X b)).comp e (zero_add p)
    exact (congrArg (fun f ↦ (Abelian.Ext.mk₀ f).comp e (zero_add p))
      (ModuleSections.unitScalar_add X a b)).trans
        ((congrArg
          (fun α : Abelian.Ext.{w} (SheafOfModules.unit X.structureSheaf)
              (SheafOfModules.unit X.structureSheaf) 0 ↦ α.comp e (zero_add p))
          (Abelian.Ext.mk₀_add (ModuleSections.unitScalar X a) (ModuleSections.unitScalar X b))).trans
          (Abelian.Ext.add_comp _ _ e (zero_add p)))
  zero_smul e := by
    change (Abelian.Ext.mk₀ (ModuleSections.unitScalar X 0)).comp e (zero_add p) = 0
    rw [ModuleSections.unitScalar_zero, Abelian.Ext.mk₀_zero]
    exact Abelian.Ext.zero_comp (SheafOfModules.unit X.structureSheaf) 0 e p (zero_add p)

/-- Coefficient morphisms preserve the explicit global-scalar action in every Ext degree. -/
theorem moduleGlobalCohomologyMap_smul {F G : ModuleCat.{w} X} (f : F ⟶ G)
    (p : ℕ) (a : globalSectionsRing X) (x : moduleGlobalCohomology (X := X) F p) :
    moduleGlobalCohomologyMap (X := X) f p (a • x) =
      a • moduleGlobalCohomologyMap (X := X) f p x := by
  exact Abelian.Ext.comp_assoc_of_third_deg_zero
    (Abelian.Ext.mk₀ (ModuleSections.unitScalar X a)) x (Abelian.Ext.mk₀ f) (zero_add p)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Ext is computed by the actual sections complex of the integer-indexed resolution.
The universe lift in the target is explicit; both directions come from the unit-Hom
identification and the injective-resolution cocycle-class equivalence. -/
def moduleGlobalCohomologyEquivSectionsHomology
    (F : ModuleCat.{w} X) (I : InjectiveResolution F) (p : ℕ) :
    moduleGlobalCohomology (X := X) F p ≃+
      (((moduleGlobalSectionsFunctor.{w} X ⋙
        forget₂ (_root_.ModuleCat.{w} (globalSectionsRing X)) AddCommGrpCat.{w} ⋙
        AddCommGrpCat.uliftFunctor.{u, w}).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I.cochainComplex).homology (p : ℤ) :=
  (moduleGlobalCohomologyEquivCohomologyClass X F I p).trans
    ((CochainComplex.HomComplex.homologyAddEquiv
      ((CochainComplex.singleFunctor (ModuleCat.{w} X) 0).obj
        (SheafOfModules.unit X.structureSheaf)) I.cochainComplex (p : ℤ)).symm.trans
      (HomologicalComplex.homologyMapIso
        (ModuleSections.homComplexSectionsIso X I.cochainComplex) (p : ℤ)).addCommGroupIsoToAddEquiv)

/-- Remove the explicit universe lift and retain the native module-valued homology
of the integer-indexed sections complex. -/
def moduleGlobalCohomologyEquivModuleCochainHomology
    (F : ModuleCat.{w} X) (I : InjectiveResolution F) (p : ℕ) :
    moduleGlobalCohomology (X := X) F p ≃+
      (((moduleGlobalSectionsFunctor.{w} X).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I.cochainComplex).homology (p : ℤ) := by
  let K := ((moduleGlobalSectionsFunctor.{w} X).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj I.cochainComplex
  let V := forget₂ (_root_.ModuleCat.{w} (globalSectionsRing X)) AddCommGrpCat.{w}
  let U := AddCommGrpCat.uliftFunctor.{u, w}
  letI : Limits.HasColimitsOfSize.{w, w} AddCommGrpCat.{w} :=
    @AddCommGrpCat.hasColimitsOfSize.{w, w, w} UnivLE.self
  letI : Limits.PreservesColimitsOfSize.{w, w} V :=
    @_root_.ModuleCat.forget₂PreservesColimitsOfSize.{w, w, w, w}
      (globalSectionsRing X) inferInstance inferInstance
  let e :
      ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((V.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).homology (p : ℤ) ≅
      U.obj (V.obj (K.homology (p : ℤ))) :=
    ((K.sc (p : ℤ)).map V).mapHomologyIso U ≪≫
      U.mapIso ((K.sc (p : ℤ)).mapHomologyIso V)
  exact ((moduleGlobalCohomologyEquivSectionsHomology X F I p).trans
    e.addCommGroupIsoToAddEquiv).trans
      (AddEquiv.ulift : ULift.{u, w} (K.homology (p : ℤ)) ≃+ K.homology (p : ℤ))

/-- In degree zero the Ext/sections comparison is normalized by the actual unit-module
morphism, evaluated at `1`. -/
def moduleGlobalCohomologyZeroSectionsEquiv (F : ModuleCat.{w} X) :
    moduleGlobalCohomology (X := X) F 0 ≃+ moduleGlobalSectionsObject.{w} X F :=
  Abelian.Ext.addEquiv₀.trans (ModuleSections.unitHomSectionsAddEquiv X F)

@[simp]
theorem moduleGlobalCohomologyZeroSectionsEquiv_mk₀ (F : ModuleCat.{w} X)
    (f : SheafOfModules.unit X.structureSheaf ⟶ F) :
    moduleGlobalCohomologyZeroSectionsEquiv X F (Abelian.Ext.mk₀ f) =
      ModuleSections.unitHomSectionsAddEquiv X F f := by
  exact congrArg (ModuleSections.unitHomSectionsAddEquiv X F)
    (Abelian.Ext.addEquiv₀.apply_symm_apply f)

/-- The degree-zero Ext/sections normalization preserves global scalars. -/
theorem moduleGlobalCohomologyZeroSectionsEquiv_smul (F : ModuleCat.{w} X)
    (a : globalSectionsRing X) (x : moduleGlobalCohomology (X := X) F 0) :
    moduleGlobalCohomologyZeroSectionsEquiv X F (a • x) =
      a • moduleGlobalCohomologyZeroSectionsEquiv X F x := by
  obtain ⟨f, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x
  change moduleGlobalCohomologyZeroSectionsEquiv X F
      ((Abelian.Ext.mk₀ (ModuleSections.unitScalar X a)).comp
        (Abelian.Ext.mk₀ f) (zero_add 0)) = _
  rw [Abelian.Ext.mk₀_comp_mk₀, moduleGlobalCohomologyZeroSectionsEquiv_mk₀]
  have hz : moduleGlobalCohomologyZeroSectionsEquiv X F (Abelian.Ext.addEquiv₀.symm f) =
      ModuleSections.unitHomSectionsAddEquiv X F f :=
    congrArg (ModuleSections.unitHomSectionsAddEquiv X F)
      (Abelian.Ext.addEquiv₀.apply_symm_apply f)
  rw [hz]
  exact ModuleSections.unitHomSectionsAddEquiv_scalar X F a f

/-- Positive Ext degrees vanish on injective coefficients by the injective-object theorem
in the derived category. -/
theorem moduleGlobalCohomology_isZero_of_injective
    (I : ModuleCat.{w} X) [Injective I] (p : ℕ) :
    Limits.IsZero (moduleGlobalCohomology (X := X) I (p + 1)) := by
  change Limits.IsZero (AddCommGrpCat.of
    (Abelian.Ext.{w} (SheafOfModules.unit X.structureSheaf) I (p + 1)))
  letI : Subsingleton (Abelian.Ext.{w} (SheafOfModules.unit X.structureSheaf) I (p + 1)) :=
    Abelian.Ext.subsingleton_of_injective (SheafOfModules.unit X.structureSheaf) I p
  exact AddCommGrpCat.isZero_of_subsingleton _

end RingedSite.Hom

namespace RingedSite.Hom.ModuleSections

universe z

variable (X : RingedSite.{u, v, w}) [UnivLE.{u, w}] [UnivLE.{u, z}]
variable [UnivLE.{max u v, z}] [HasInjectiveResolutions (ModuleCat.{z} X)]

/-- Module-valued global sections are left exact: evaluate at each object, restrict scalars
along `Γ(X, 𝒪_X) → 𝒪_X(U)`, and then take the limit of the section diagram. -/
instance globalSections_preservesFiniteLimits :
    Limits.PreservesFiniteLimits (moduleGlobalSectionsFunctor.{z} X) := by
  letI : Limits.PreservesFiniteLimits (moduleGlobalSectionsDiagramFunctor.{z} X) :=
    preservesFiniteLimits_of_evaluation _ (fun U ↦ by
      change Limits.PreservesFiniteLimits
        (SheafOfModules.evaluation.{z} X.structureSheaf U ⋙
          _root_.ModuleCat.restrictScalars ((globalSectionsRingHom X).app U).hom)
      letI : Limits.PreservesFiniteLimits
          (_root_.ModuleCat.restrictScalars.{z} ((globalSectionsRingHom X).app U).hom) := by
        constructor
        intro J _ _
        constructor
        intro K
        exact _root_.ModuleCat.preservesLimit_restrictScalars _ K
      infer_instance)
  unfold moduleGlobalSectionsFunctor
  infer_instance

/-- Ordinary right-derived global sections, retaining the action of `Γ(X, 𝒪_X)`.
This construction uses the native module-valued sections functor and does not select an
isomorphism from the proposition-valued Ext comparison above. -/
abbrev cohomologyFunctor (p : ℕ) :
    ModuleCat.{z} X ⥤ _root_.ModuleCat.{z} (globalSectionsRing X) :=
  (moduleGlobalSectionsFunctor.{z} X).rightDerived p

/-- Global sections of the actual terms and differentials of an injective resolution. -/
abbrev resolutionComplex {F : ModuleCat.{z} X} (I : InjectiveResolution F) :
    CochainComplex (_root_.ModuleCat.{z} (globalSectionsRing X)) ℕ :=
  ((moduleGlobalSectionsFunctor.{z} X).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    I.cocomplex

/-- Cohomology computed inside the category of modules over the global-sections ring. -/
abbrev resolutionHomology {F : ModuleCat.{z} X} (I : InjectiveResolution F) (p : ℕ) :
    _root_.ModuleCat.{z} (globalSectionsRing X) :=
  (resolutionComplex X I).homology p

/-- The canonical, two-sided, scalar-preserving computation in every degree.
Both maps are supplied by mathlib's comparison of injective resolutions up to homotopy. -/
def resolutionIso {F : ModuleCat.{z} X} (I : InjectiveResolution F) (p : ℕ) :
    (cohomologyFunctor X p).obj F ≅ resolutionHomology X I p :=
  I.isoRightDerivedObj (moduleGlobalSectionsFunctor.{z} X) p

/-- The actual forward computation map. -/
abbrev resolutionComparison {F : ModuleCat.{z} X} (I : InjectiveResolution F) (p : ℕ) :=
  (resolutionIso X I p).hom

/-- The actual reverse computation map, obtained from the homotopy comparison of resolutions. -/
abbrev resolutionInverse {F : ModuleCat.{z} X} (I : InjectiveResolution F) (p : ℕ) :=
  (resolutionIso X I p).inv

@[simp, reassoc]
theorem resolutionComparison_inverse {F : ModuleCat.{z} X}
    (I : InjectiveResolution F) (p : ℕ) :
    resolutionComparison X I p ≫ resolutionInverse X I p = 𝟙 _ :=
  (resolutionIso X I p).hom_inv_id

@[simp, reassoc]
theorem resolutionInverse_comparison {F : ModuleCat.{z} X}
    (I : InjectiveResolution F) (p : ℕ) :
    resolutionInverse X I p ≫ resolutionComparison X I p = 𝟙 _ :=
  (resolutionIso X I p).inv_hom_id

/-- Coefficient naturality for any compatible map of injective resolutions. -/
@[reassoc]
theorem resolutionComparison_naturality {F G : ModuleCat.{z} X} (f : F ⟶ G)
    (I : InjectiveResolution F) (J : InjectiveResolution G)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0)
    (p : ℕ) :
    (cohomologyFunctor X p).map f ≫ resolutionComparison X J p =
      resolutionComparison X I p ≫
        HomologicalComplex.homologyMap
          (((moduleGlobalSectionsFunctor.{z} X).mapHomologicalComplex
            (ComplexShape.up ℕ)).map φ) p :=
  InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ hφ (moduleGlobalSectionsFunctor.{z} X) p

/-- Coefficient naturality of the reverse computation map. -/
@[reassoc]
theorem resolutionInverse_naturality {F G : ModuleCat.{z} X} (f : F ⟶ G)
    (I : InjectiveResolution F) (J : InjectiveResolution G)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0)
    (p : ℕ) :
    resolutionInverse X I p ≫ (cohomologyFunctor X p).map f =
      HomologicalComplex.homologyMap
          (((moduleGlobalSectionsFunctor.{z} X).mapHomologicalComplex
            (ComplexShape.up ℕ)).map φ) p ≫ resolutionInverse X J p :=
  InjectiveResolution.isoRightDerivedObj_inv_naturality f I J φ hφ (moduleGlobalSectionsFunctor.{z} X) p

/-- The forward comparison commutes with every global scalar. -/
@[simp]
theorem resolutionComparison_smul {F : ModuleCat.{z} X} (I : InjectiveResolution F)
    (p : ℕ) (a : globalSectionsRing X) (x : (cohomologyFunctor X p).obj F) :
    (resolutionComparison X I p).hom (a • x) =
      a • (resolutionComparison X I p).hom x :=
  (resolutionComparison X I p).hom.map_smul a x

/-- The reverse comparison commutes with every global scalar. -/
@[simp]
theorem resolutionInverse_smul {F : ModuleCat.{z} X} (I : InjectiveResolution F)
    (p : ℕ) (a : globalSectionsRing X) (x : resolutionHomology X I p) :
    (resolutionInverse X I p).hom (a • x) = a • (resolutionInverse X I p).hom x :=
  (resolutionInverse X I p).hom.map_smul a x

/-- The degree-zero unit, before imposing left exactness. -/
abbrev toCohomologyZero : moduleGlobalSectionsFunctor.{z} X ⟶ cohomologyFunctor X 0 :=
  (moduleGlobalSectionsFunctor.{z} X).toRightDerivedZero

/-- The degree-zero comparison sends the unit to the cocycle induced by the augmentation.
Thus the computation is normalized by the actual resolution map `F ⟶ I⁰`. -/
@[reassoc]
theorem toCohomologyZero_resolutionComparison {F : ModuleCat.{z} X}
    (I : InjectiveResolution F) :
    (toCohomologyZero X).app F ≫ resolutionComparison X I 0 =
      I.toRightDerivedZero' (moduleGlobalSectionsFunctor.{z} X) ≫
        (CochainComplex.isoHomologyπ₀ (resolutionComplex X I)).hom := by
  rw [show (toCohomologyZero X).app F = _ from
    I.toRightDerivedZero_eq (moduleGlobalSectionsFunctor.{z} X)]
  simp only [Category.assoc, resolutionComparison,
    resolutionIso, Iso.inv_hom_id, Category.comp_id]

/-- Left exactness identifies degree zero with the original module of global sections.
Invertibility here is proved from the kernel of the injective-resolution augmentation. -/
def cohomologyZeroIso : cohomologyFunctor X 0 ≅ moduleGlobalSectionsFunctor.{z} X :=
  (moduleGlobalSectionsFunctor.{z} X).rightDerivedZeroIsoSelf

@[simp, reassoc]
theorem cohomologyZeroIso_unit :
    (cohomologyZeroIso X).hom ≫ toCohomologyZero X = 𝟙 _ :=
  (moduleGlobalSectionsFunctor.{z} X).rightDerivedZeroIsoSelf_hom_inv_id

@[simp, reassoc]
theorem unit_cohomologyZeroIso :
    toCohomologyZero X ≫ (cohomologyZeroIso X).hom = 𝟙 _ :=
  (moduleGlobalSectionsFunctor.{z} X).rightDerivedZeroIsoSelf_inv_hom_id

/-- The positive-degree vanishing used for injective coefficients is proved by the
concentrated resolution of an injective object, rather than assumed as acyclicity data. -/
theorem isZero_cohomologyFunctor_obj_injective_succ (I : ModuleCat.{z} X)
    [Injective I] (p : ℕ) :
    Limits.IsZero ((cohomologyFunctor X (p + 1)).obj I) :=
  (moduleGlobalSectionsFunctor.{z} X).isZero_rightDerived_obj_injective_succ p I

/-- The same injective vanishing in the resolution-homology model. -/
theorem isZero_resolutionHomology_injective_succ {I : ModuleCat.{z} X}
    [Injective I] (J : InjectiveResolution I) (p : ℕ) :
    Limits.IsZero (resolutionHomology X J (p + 1)) :=
  (isZero_cohomologyFunctor_obj_injective_succ X I p).of_iso
    (resolutionIso X J (p + 1)).symm

/-- Restricting the sections of the integer extension recovers the original sections
complex, term by term and differential by differential. -/
def resolutionCochainRestrictionIso {F : ModuleCat.{z} X} (I : InjectiveResolution F) :
    (((moduleGlobalSectionsFunctor.{z} X).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I.cochainComplex).restriction ComplexShape.embeddingUpNat ≅
      resolutionComplex X I :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (moduleGlobalSectionsFunctor.{z} X).mapIso
      (I.cochainComplexXIso (n : ℤ) n rfl))
    (fun i j _ ↦ by
      change (moduleGlobalSectionsFunctor.{z} X).map _ ≫
          (moduleGlobalSectionsFunctor.{z} X).map _ =
        (moduleGlobalSectionsFunctor.{z} X).map _ ≫
          (moduleGlobalSectionsFunctor.{z} X).map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply (moduleGlobalSectionsFunctor.{z} X).congr_map
      change (I.cochainComplexXIso (i : ℤ) i rfl).hom ≫ I.cocomplex.d i j =
        I.cochainComplex.d (i : ℤ) (j : ℤ) ≫ (I.cochainComplexXIso (j : ℤ) j rfl).hom
      rw [I.cochainComplex_d (i : ℤ) (j : ℤ) i j rfl rfl]
      simp)

/-- The integer-indexed and natural-number-indexed sections homologies agree as modules.
Degree zero uses cycles and the vanishing negative term; positive degrees use restriction
of the three terms computing homology. -/
def resolutionCochainHomologyIso {F : ModuleCat.{z} X} (I : InjectiveResolution F) :
    (p : ℕ) →
      (((moduleGlobalSectionsFunctor.{z} X).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I.cochainComplex).homology (p : ℤ) ≅
        resolutionHomology X I p
  | 0 => by
      let K := ((moduleGlobalSectionsFunctor.{z} X).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I.cochainComplex
      have hprev : (ComplexShape.up ℤ).prev 0 = (-1 : ℤ) :=
        (ComplexShape.up ℤ).prev_eq' (by decide)
      have hd : K.d (-1) 0 = 0 :=
        (CochainComplex.isZero_of_isStrictlyGE K 0 (-1) (by decide)).eq_of_src _ _
      exact (K.isoHomologyπ (-1) 0 hprev hd).symm ≪≫
        (K.restrictionCyclesIso ComplexShape.embeddingUpNat 0 1
          (CochainComplex.next ℕ 0) rfl rfl (CochainComplex.next ℤ 0)).symm ≪≫
        CochainComplex.isoHomologyπ₀ (K.restriction ComplexShape.embeddingUpNat) ≪≫
        HomologicalComplex.homologyMapIso (resolutionCochainRestrictionIso X I) 0
  | q + 1 => by
      let K := ((moduleGlobalSectionsFunctor.{z} X).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I.cochainComplex
      exact (K.restrictionHomologyIso ComplexShape.embeddingUpNat q (q + 1) (q + 2)
          ((ComplexShape.up ℕ).prev_eq' (by rfl))
          ((ComplexShape.up ℕ).next_eq' (by rfl)) rfl rfl rfl
          ((ComplexShape.up ℤ).prev_eq' (by simp))
          ((ComplexShape.up ℤ).next_eq' (by simp; omega))).symm ≪≫
        HomologicalComplex.homologyMapIso (resolutionCochainRestrictionIso X I) (q + 1)

section Forget

variable [HasWeakSheafify X.siteTopology AddCommGrpCat.{z}]
variable [HasGlobalSectionsFunctor X.siteTopology AddCommGrpCat.{z}]

/-- The forgetful comparison acts on the actual terms and differentials of every complex. -/
def sectionsComplexForgetIso :
    (moduleGlobalSectionsFunctor.{z} X).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X))
          AddCommGrpCat.{z}).mapHomologicalComplex (ComplexShape.up ℕ) ≅
      (moduleGlobalSectionsAdditiveFunctor.{z} X).mapHomologicalComplex (ComplexShape.up ℕ) :=
  Functor.mapHomologicalComplexCompIso (globalSectionsForgetIso X) _

/-- Forgetting scalars in resolution homology gives the additive sections homology.
The inverse uses preservation of kernels and cokernels by the module forgetful functor. -/
def resolutionForgetHomologyIso {F : ModuleCat.{z} X}
    (I : InjectiveResolution F) (p : ℕ) :
    (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}).obj
        (resolutionHomology X I p) ≅
      (((moduleGlobalSectionsAdditiveFunctor.{z} X).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I.cocomplex).homology p := by
  let V := forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}
  letI : Limits.PreservesColimitsOfSize.{z, z} V :=
    @_root_.ModuleCat.forget₂PreservesColimitsOfSize (globalSectionsRing X) inferInstance
      (inferInstance : Limits.HasColimitsOfSize.{z, z} AddCommGrpCat.{z})
  exact (((resolutionComplex X I).sc p).mapHomologyIso
      (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z})).symm ≪≫
    HomologicalComplex.homologyMapIso ((sectionsComplexForgetIso X).app I.cocomplex) p

/-- A two-sided comparison from native module right-derived cohomology to the actual
additive sections complex of a specified injective resolution, in every degree. -/
def cohomologyForgetResolutionIso {F : ModuleCat.{z} X}
    (I : InjectiveResolution F) (p : ℕ) :
    (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}).obj
        ((cohomologyFunctor X p).obj F) ≅
      (((moduleGlobalSectionsAdditiveFunctor.{z} X).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I.cocomplex).homology p :=
  (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}).mapIso
      (resolutionIso X I p) ≪≫ resolutionForgetHomologyIso X I p

/-- Both ordinary right-derived models agree after forgetting the global scalar action. -/
def cohomologyForgetIso {F : ModuleCat.{z} X}
    (I : InjectiveResolution F) (p : ℕ) :
    (forget₂ (_root_.ModuleCat.{z} (globalSectionsRing X)) AddCommGrpCat.{z}).obj
        ((cohomologyFunctor X p).obj F) ≅
      ((moduleGlobalSectionsAdditiveFunctor.{z} X).rightDerived p).obj F :=
  cohomologyForgetResolutionIso X I p ≪≫
    (I.isoRightDerivedObj (moduleGlobalSectionsAdditiveFunctor.{z} X) p).symm

end Forget

end RingedSite.Hom.ModuleSections

namespace RingedSite.Hom.ModuleSections

variable (X : RingedSite.{u, v, w}) [UnivLE.{u, w}] [UnivLE.{max u v, w}]
variable [HasInjectiveResolutions (ModuleCat.{w} X)] [HasExt (ModuleCat.{w} X)]

/-- The actual all-degree Ext/sections computation, with both directions specified.
No isomorphism is selected from an admitted `IsIsomorphic` statement. -/
def extResolutionEquiv (F : ModuleCat.{w} X) (I : InjectiveResolution F) (p : ℕ) :
    moduleGlobalCohomology (X := X) F p ≃+ resolutionHomology X I p :=
  (moduleGlobalCohomologyEquivModuleCochainHomology X F I p).trans
    (resolutionCochainHomologyIso X I p).toLinearEquiv.toAddEquiv

/-- The reverse of `extResolutionEquiv` followed by the native resolution computation
identifies Ext with the underlying group of module-valued right-derived cohomology. -/
def extCohomologyEquiv (F : ModuleCat.{w} X) (I : InjectiveResolution F) (p : ℕ) :
    moduleGlobalCohomology (X := X) F p ≃+ (cohomologyFunctor X p).obj F :=
  (extResolutionEquiv X F I p).trans (resolutionIso X I p).symm.toLinearEquiv.toAddEquiv

end RingedSite.Hom.ModuleSections
