module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.NatMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSiteTensorUnit
public import ReasLib.CategoryTheory.GradedObject.Monoid
import Mathlib.Tactic.CrossRefAttribute

/-!
# The graded exterior algebra as a monoid object

The exterior-power sheaves and their fixed-degree multiplication are assembled into Mathlib's
canonical monoid-object category of naturally graded module sheaves.  This is the categorical
owner; sectionwise graded-algebra structures are derived or compatibility-facing presentations.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonObj

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.ExteriorPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (𝒪 : Sheaf J CommRingCat.{max u v})

/-- The naturally graded object whose degree `n` is the exterior-power sheaf `Λ^n(F)`. -/
@[stacks 01CF "graded object of exterior powers"]
noncomputable abbrev gradedObject (F : ringedSiteModuleCategory J 𝒪) :
    GradedObject ℕ (ringedSiteModuleCategory J 𝒪) :=
  sheaf 𝒪 F

/-- The homogeneous degree-zero unit, with the structure module identified with the categorical
tensor unit. -/
@[stacks 01CF "unit of the graded exterior monoid"]
noncomputable def gradedOne (F : ringedSiteModuleCategory J 𝒪) :
    𝟙_ (ringedSiteModuleCategory J 𝒪) ⟶ gradedObject 𝒪 F 0 :=
  (unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).inv ≫ one 𝒪 F

/-- Multiplication between two homogeneous components of the graded exterior object. -/
@[stacks 01CF "homogeneous multiplication of the graded exterior monoid"]
noncomputable def gradedMul (F : ringedSiteModuleCategory J 𝒪) (n m : ℕ) :
    MonoidalCategory.tensorObj (gradedObject 𝒪 F n) (gradedObject 𝒪 F m) ⟶
      gradedObject 𝒪 F (n + m) :=
  mul 𝒪 F n m

/-- The assembled unit morphism of the naturally graded exterior object. -/
noncomputable def oneHom (F : ringedSiteModuleCategory J 𝒪) :
    𝟙_ (GradedObject ℕ (ringedSiteModuleCategory J 𝒪)) ⟶ gradedObject 𝒪 F :=
  GradedObject.Monoidal.oneHom (gradedObject 𝒪 F) (gradedOne 𝒪 F)

private theorem oneHom_zero (F : ringedSiteModuleCategory J 𝒪) :
    oneHom 𝒪 F 0 = GradedObject.Monoidal.tensorUnit₀.hom ≫ gradedOne 𝒪 F := by
  simp only [oneHom, GradedObject.Monoidal.oneHom,
    eqToHom_refl, Category.comp_id]
  rfl

/-- The assembled multiplication morphism of the naturally graded exterior object. -/
noncomputable def mulHom (F : ringedSiteModuleCategory J 𝒪) :
    gradedObject 𝒪 F ⊗ gradedObject 𝒪 F ⟶ gradedObject 𝒪 F :=
  GradedObject.Monoidal.mulHom (gradedObject 𝒪 F) (gradedMul 𝒪 F)

@[reassoc]
private theorem ι_mulHom (F : ringedSiteModuleCategory J 𝒪)
    (i j n : ℕ) (h : i + j = n) :
    GradedObject.Monoidal.ιTensorObj (gradedObject 𝒪 F) (gradedObject 𝒪 F) i j n h ≫
        mulHom 𝒪 F n = gradedMul 𝒪 F i j ≫ eqToHom (congrArg (gradedObject 𝒪 F) h) := by
  unfold mulHom GradedObject.Monoidal.mulHom
  apply GradedObject.Monoidal.ι_tensorObjDesc

/-- The assembled exterior unit is a left identity. -/
theorem oneHom_mulHom (F : ringedSiteModuleCategory J 𝒪) :
    oneHom 𝒪 F ▷ gradedObject 𝒪 F ≫ mulHom 𝒪 F =
      (λ_ (gradedObject 𝒪 F)).hom := by
  rw [← cancel_epi (λ_ (gradedObject 𝒪 F)).inv, Iso.inv_hom_id]
  apply GradedObject.hom_ext
  intro n
  change (GradedObject.Monoidal.leftUnitor (gradedObject 𝒪 F)).inv n ≫
      (GradedObject.Monoidal.tensorHom (oneHom 𝒪 F) (𝟙 (gradedObject 𝒪 F)) n ≫
        mulHom 𝒪 F n) = 𝟙 _
  rw [GradedObject.Monoidal.leftUnitor_inv_apply]
  simp only [Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc,
    GradedObject.categoryOfGradedObjects_id, ι_mulHom, oneHom_zero, tensorHom_id,
    comp_whiskerRight]
  rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  dsimp only [gradedObject, gradedMul]
  rw [gradedOne, comp_whiskerRight, Category.assoc, ← one_mul 𝒪 F n]
  exact Iso.inv_hom_id _

/-- The assembled exterior unit is a right identity. -/
theorem mulHom_oneHom (F : ringedSiteModuleCategory J 𝒪) :
    gradedObject 𝒪 F ◁ oneHom 𝒪 F ≫ mulHom 𝒪 F =
      (ρ_ (gradedObject 𝒪 F)).hom := by
  rw [← cancel_epi (ρ_ (gradedObject 𝒪 F)).inv, Iso.inv_hom_id]
  apply GradedObject.hom_ext
  intro n
  change (GradedObject.Monoidal.rightUnitor (gradedObject 𝒪 F)).inv n ≫
      (GradedObject.Monoidal.tensorHom (𝟙 (gradedObject 𝒪 F)) (oneHom 𝒪 F) n ≫
        mulHom 𝒪 F n) = 𝟙 _
  rw [GradedObject.Monoidal.rightUnitor_inv_apply]
  simp only [Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc,
    GradedObject.categoryOfGradedObjects_id, ι_mulHom, oneHom_zero, id_tensorHom,
    MonoidalCategory.whiskerLeft_comp]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    whiskerLeft_id, Category.id_comp]
  dsimp only [gradedObject, gradedMul]
  rw [gradedOne, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← mul_one 𝒪 F n]
  exact Iso.inv_hom_id _

/-- The assembled exterior multiplication is associative. -/
theorem mulHom_assoc (F : ringedSiteModuleCategory J 𝒪) :
    (mulHom 𝒪 F ▷ gradedObject 𝒪 F) ≫ mulHom 𝒪 F =
      (α_ (gradedObject 𝒪 F) (gradedObject 𝒪 F) (gradedObject 𝒪 F)).hom ≫
        (gradedObject 𝒪 F ◁ mulHom 𝒪 F) ≫ mulHom 𝒪 F := by
  apply GradedObject.hom_ext
  intro n
  change GradedObject.Monoidal.tensorHom (mulHom 𝒪 F) (𝟙 (gradedObject 𝒪 F)) n ≫
      mulHom 𝒪 F n =
    (GradedObject.Monoidal.associator (gradedObject 𝒪 F) (gradedObject 𝒪 F)
      (gradedObject 𝒪 F)).hom n ≫
      GradedObject.Monoidal.tensorHom (𝟙 (gradedObject 𝒪 F)) (mulHom 𝒪 F) n ≫
        mulHom 𝒪 F n
  apply GradedObject.Monoidal.tensorObj₃'_ext
  intro i j k h
  subst n
  simp only [GradedObject.Monoidal.ιTensorObj₃'_associator_hom_assoc]
  dsimp only [GradedObject.Monoidal.ιTensorObj₃', GradedObject.Monoidal.ιTensorObj₃]
  simp only [Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc,
    GradedObject.categoryOfGradedObjects_id, ι_mulHom, eqToHom_refl, Category.comp_id,
    tensorHom_id, id_tensorHom, ← comp_whiskerRight_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ι_mulHom]
  rw [← cancel_mono (eqToHom (congrArg (sheaf 𝒪 F) (Nat.add_assoc i j k)))]
  simpa only [gradedObject, gradedMul, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id] using
    (mul_assoc 𝒪 F i j k).symm

/-- The canonical monoid-object structure on the naturally graded exterior powers. -/
@[stacks 01CF "graded exterior monoid object", implicit_reducible]
noncomputable def monObj (F : ringedSiteModuleCategory J 𝒪) :
    MonObj (gradedObject 𝒪 F) :=
  GradedObject.Monoidal.monObj (gradedObject 𝒪 F) (gradedOne 𝒪 F) (gradedMul 𝒪 F)
    (oneHom_mulHom 𝒪 F) (mulHom_oneHom 𝒪 F) (mulHom_assoc 𝒪 F)

/-- The graded exterior algebra bundled in Mathlib's category of monoid objects. -/
@[stacks 01CF "bundled graded exterior algebra", implicit_reducible]
noncomputable def mon (F : ringedSiteModuleCategory J 𝒪) :
    Mon (GradedObject ℕ (ringedSiteModuleCategory J 𝒪)) :=
  GradedObject.Monoidal.mon (gradedObject 𝒪 F) (gradedOne 𝒪 F) (gradedMul 𝒪 F)
    (oneHom_mulHom 𝒪 F) (mulHom_oneHom 𝒪 F) (mulHom_assoc 𝒪 F)

/-- The underlying graded object of the bundled exterior algebra is the exterior-power family. -/
@[simp]
theorem mon_X (F : ringedSiteModuleCategory J 𝒪) :
    (mon 𝒪 F).X = gradedObject 𝒪 F := rfl

/-- The unit of the bundled exterior algebra is the assembled degree-zero exterior unit. -/
@[simp]
theorem mon_one (F : ringedSiteModuleCategory J 𝒪) :
    η[(mon 𝒪 F).X] = oneHom 𝒪 F := rfl

/-- The multiplication of the bundled exterior algebra is assembled from the fixed-degree
exterior multiplication maps. -/
@[simp]
theorem mon_mul (F : ringedSiteModuleCategory J 𝒪) :
    μ[(mon 𝒪 F).X] = mulHom 𝒪 F := rfl

/-- On the summand of degrees `(n, m)`, bundled exterior multiplication is the canonical
fixed-degree exterior multiplication. -/
@[reassoc (attr := simp)]
theorem ι_mon_mul_add (F : ringedSiteModuleCategory J 𝒪) (n m : ℕ) :
    GradedObject.Monoidal.ιTensorObj (gradedObject 𝒪 F) (gradedObject 𝒪 F)
        n m (n + m) rfl ≫ μ[(mon 𝒪 F).X] (n + m) = gradedMul 𝒪 F n m := by
  change GradedObject.Monoidal.ιTensorObj (gradedObject 𝒪 F) (gradedObject 𝒪 F)
      n m (n + m) rfl ≫ mulHom 𝒪 F (n + m) = gradedMul 𝒪 F n m
  simpa only [eqToHom_refl, Category.comp_id] using ι_mulHom 𝒪 F n m (n + m) rfl

/-- The morphism of graded exterior-power objects induced by a module-sheaf morphism. -/
noncomputable def mapHom {F G : ringedSiteModuleCategory J 𝒪} (f : F ⟶ G) :
    gradedObject 𝒪 F ⟶ gradedObject 𝒪 G :=
  fun n ↦ map 𝒪 f n

/-- The degree-`n` component of the induced graded exterior-power morphism. -/
@[simp]
theorem mapHom_apply {F G : ringedSiteModuleCategory J 𝒪} (f : F ⟶ G) (n : ℕ) :
    mapHom 𝒪 f n = map 𝒪 f n := rfl

/-- The induced graded exterior-power morphism preserves identity morphisms. -/
theorem mapHom_id (F : ringedSiteModuleCategory J 𝒪) :
    mapHom 𝒪 (𝟙 F) = 𝟙 (gradedObject 𝒪 F) := by
  funext n
  exact (functor 𝒪 n).map_id F

/-- The induced graded exterior-power morphism preserves composition. -/
theorem mapHom_comp {F G H : ringedSiteModuleCategory J 𝒪}
    (f : F ⟶ G) (g : G ⟶ H) :
    mapHom 𝒪 (f ≫ g) = mapHom 𝒪 f ≫ mapHom 𝒪 g := by
  funext n
  exact (functor 𝒪 n).map_comp f g

/-- Exterior powers as a functor to naturally graded module sheaves. -/
@[stacks 01CF "graded exterior-power functor"]
noncomputable def gradedObjectFunctor :
    ringedSiteModuleCategory J 𝒪 ⥤ GradedObject ℕ (ringedSiteModuleCategory J 𝒪) where
  obj := gradedObject 𝒪
  map := mapHom 𝒪
  map_id := mapHom_id 𝒪
  map_comp := mapHom_comp 𝒪

/-- The induced graded exterior-power morphism preserves the assembled unit. -/
theorem mapHom_one {F G : ringedSiteModuleCategory J 𝒪} (f : F ⟶ G) :
    oneHom 𝒪 F ≫ mapHom 𝒪 f = oneHom 𝒪 G := by
  apply GradedObject.hom_ext
  intro n
  by_cases hn : n = 0
  · subst n
    change oneHom 𝒪 F 0 ≫ mapHom 𝒪 f 0 = oneHom 𝒪 G 0
    rw [oneHom_zero, oneHom_zero]
    simp only [gradedOne, mapHom_apply, Category.assoc, one_naturality]
  · exact (GradedObject.Monoidal.isInitialTensorUnitApply n hn).hom_ext _ _

/-- The induced graded exterior-power morphism preserves the assembled multiplication. -/
theorem mapHom_mul {F G : ringedSiteModuleCategory J 𝒪} (f : F ⟶ G) :
    mulHom 𝒪 F ≫ mapHom 𝒪 f =
      (mapHom 𝒪 f ⊗ₘ mapHom 𝒪 f) ≫ mulHom 𝒪 G := by
  apply GradedObject.hom_ext
  intro n
  change mulHom 𝒪 F n ≫ mapHom 𝒪 f n =
    GradedObject.Monoidal.tensorHom (mapHom 𝒪 f) (mapHom 𝒪 f) n ≫ mulHom 𝒪 G n
  apply GradedObject.Monoidal.tensorObj_ext
  intro i j h
  subst n
  simpa only [Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc, ι_mulHom,
    ι_mulHom_assoc,
    eqToHom_refl, Category.comp_id, Category.id_comp, mapHom_apply, gradedMul,
    gradedObject] using
    (mul_naturality 𝒪 f i j).symm

/-- The exterior-algebra monoid morphism induced by a module-sheaf morphism. -/
noncomputable def monMap {F G : ringedSiteModuleCategory J 𝒪} (f : F ⟶ G) :
    mon 𝒪 F ⟶ mon 𝒪 G :=
  Mon.Hom.mk' (mapHom 𝒪 f) (mapHom_one 𝒪 f) (mapHom_mul 𝒪 f)

/-- The degree-`n` component of the underlying exterior-algebra morphism. -/
@[simp]
theorem monMap_hom_apply
    {F G : ringedSiteModuleCategory J 𝒪} (f : F ⟶ G) (n : ℕ) :
    (monMap 𝒪 f).hom n = map 𝒪 f n := rfl

/-- The exterior-algebra monoid map associated to an identity is the identity. -/
theorem monMap_id (F : ringedSiteModuleCategory J 𝒪) :
    monMap 𝒪 (𝟙 F) = 𝟙 (mon 𝒪 F) := by
  apply Mon.Hom.ext
  exact mapHom_id 𝒪 F

/-- Exterior-algebra monoid maps preserve composition. -/
theorem monMap_comp {F G H : ringedSiteModuleCategory J 𝒪}
    (f : F ⟶ G) (g : G ⟶ H) :
    monMap 𝒪 (f ≫ g) = monMap 𝒪 f ≫ monMap 𝒪 g := by
  apply Mon.Hom.ext
  exact mapHom_comp 𝒪 f g

/-- The canonical exterior-algebra functor to graded monoid objects. -/
@[stacks 01CF "graded exterior-algebra monoid functor"]
noncomputable def monFunctor :
    ringedSiteModuleCategory J 𝒪 ⥤
      Mon (GradedObject ℕ (ringedSiteModuleCategory J 𝒪)) where
  obj := mon 𝒪
  map := monMap 𝒪
  map_id := monMap_id 𝒪
  map_comp := monMap_comp 𝒪

/-- Forgetting multiplication from the exterior-algebra functor recovers exterior powers. -/
theorem monFunctor_comp_forget :
    monFunctor 𝒪 ⋙ Mon.forget (GradedObject ℕ (ringedSiteModuleCategory J 𝒪)) =
      gradedObjectFunctor 𝒪 := rfl

end SheafOfModules.RingedSite.ExteriorPower

