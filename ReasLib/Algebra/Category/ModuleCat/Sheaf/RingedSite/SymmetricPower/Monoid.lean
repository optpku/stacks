module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.NatMonoidal
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.Tactic.CrossRefAttribute

/-!
# The graded symmetric algebra as a commutative monoid object

Symmetric powers, their multiplication maps, and the degree-zero unit assemble into a canonical
commutative monoid object in Mathlib's symmetric monoidal category of naturally graded module
sheaves.  Both the commutative-monoid functor and its standard forgetful views are exposed.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonObj

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.SymmetricPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})

/-- The naturally graded object whose degree `n` is the symmetric-power sheaf `Sym^[n](F)`. -/
@[stacks 01CF "graded object of symmetric powers"]
noncomputable abbrev gradedObject (F : ringedSiteModuleCategory J O) :
    GradedObject ℕ (ringedSiteModuleCategory J O) :=
  sheaf O F

/-- The homogeneous degree-zero unit of the graded symmetric-power object. -/
@[stacks 01CF "unit of the graded symmetric monoid"]
noncomputable def gradedOne (F : ringedSiteModuleCategory J O) :
    𝟙_ (ringedSiteModuleCategory J O) ⟶ gradedObject O F 0 :=
  (unitIsoTensorUnit (J := J) (𝒪 := O)).inv ≫ one O F

/-- Multiplication between two homogeneous components of the graded symmetric-power object. -/
@[stacks 01CF "homogeneous multiplication of the graded symmetric monoid"]
noncomputable def gradedMul (F : ringedSiteModuleCategory J O) (n m : ℕ) :
    MonoidalCategory.tensorObj (gradedObject O F n) (gradedObject O F m) ⟶
      gradedObject O F (n + m) :=
  mul O F n m

/-- The assembled unit morphism of the naturally graded symmetric-power object. -/
noncomputable def oneHom (F : ringedSiteModuleCategory J O) :
    𝟙_ (GradedObject ℕ (ringedSiteModuleCategory J O)) ⟶ gradedObject O F :=
  GradedObject.Monoidal.oneHom (gradedObject O F) (gradedOne O F)

private theorem oneHom_zero (F : ringedSiteModuleCategory J O) :
    oneHom O F 0 = GradedObject.Monoidal.tensorUnit₀.hom ≫ gradedOne O F := by
  simp only [oneHom, GradedObject.Monoidal.oneHom,
    eqToHom_refl, Category.comp_id]
  rfl

/-- The assembled multiplication morphism of the naturally graded symmetric-power object. -/
noncomputable def mulHom (F : ringedSiteModuleCategory J O) :
    gradedObject O F ⊗ gradedObject O F ⟶ gradedObject O F :=
  GradedObject.Monoidal.mulHom (gradedObject O F) (gradedMul O F)

@[reassoc]
private theorem ι_mulHom (F : ringedSiteModuleCategory J O)
    (i j n : ℕ) (h : i + j = n) :
    GradedObject.Monoidal.ιTensorObj (gradedObject O F) (gradedObject O F) i j n h ≫
        mulHom O F n = gradedMul O F i j ≫ eqToHom (congrArg (gradedObject O F) h) := by
  unfold mulHom GradedObject.Monoidal.mulHom
  apply GradedObject.Monoidal.ι_tensorObjDesc

/-- The assembled symmetric-power unit is a left identity. -/
theorem oneHom_mulHom (F : ringedSiteModuleCategory J O) :
    oneHom O F ▷ gradedObject O F ≫ mulHom O F =
      (λ_ (gradedObject O F)).hom := by
  rw [← cancel_epi (λ_ (gradedObject O F)).inv, Iso.inv_hom_id]
  apply GradedObject.hom_ext
  intro n
  change (GradedObject.Monoidal.leftUnitor (gradedObject O F)).inv n ≫
      (GradedObject.Monoidal.tensorHom (oneHom O F) (𝟙 (gradedObject O F)) n ≫
        mulHom O F n) = 𝟙 _
  rw [GradedObject.Monoidal.leftUnitor_inv_apply]
  simp only [Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc,
    GradedObject.categoryOfGradedObjects_id, ι_mulHom, oneHom_zero, tensorHom_id,
    comp_whiskerRight]
  rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  dsimp only [gradedObject, gradedMul]
  rw [gradedOne, comp_whiskerRight, Category.assoc, ← one_mul O F n]
  exact Iso.inv_hom_id _

/-- The assembled symmetric-power unit is a right identity. -/
theorem mulHom_oneHom (F : ringedSiteModuleCategory J O) :
    gradedObject O F ◁ oneHom O F ≫ mulHom O F =
      (ρ_ (gradedObject O F)).hom := by
  rw [← cancel_epi (ρ_ (gradedObject O F)).inv, Iso.inv_hom_id]
  apply GradedObject.hom_ext
  intro n
  change (GradedObject.Monoidal.rightUnitor (gradedObject O F)).inv n ≫
      (GradedObject.Monoidal.tensorHom (𝟙 (gradedObject O F)) (oneHom O F) n ≫
        mulHom O F n) = 𝟙 _
  rw [GradedObject.Monoidal.rightUnitor_inv_apply]
  simp only [Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc,
    GradedObject.categoryOfGradedObjects_id, ι_mulHom, oneHom_zero, id_tensorHom,
    MonoidalCategory.whiskerLeft_comp]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    whiskerLeft_id, Category.id_comp]
  dsimp only [gradedObject, gradedMul]
  rw [gradedOne, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← mul_one O F n]
  exact Iso.inv_hom_id _

/-- The assembled symmetric-power multiplication is associative. -/
theorem mulHom_assoc (F : ringedSiteModuleCategory J O) :
    (mulHom O F ▷ gradedObject O F) ≫ mulHom O F =
      (α_ (gradedObject O F) (gradedObject O F) (gradedObject O F)).hom ≫
        (gradedObject O F ◁ mulHom O F) ≫ mulHom O F := by
  apply GradedObject.hom_ext
  intro n
  change GradedObject.Monoidal.tensorHom (mulHom O F) (𝟙 (gradedObject O F)) n ≫
      mulHom O F n =
    (GradedObject.Monoidal.associator (gradedObject O F) (gradedObject O F)
      (gradedObject O F)).hom n ≫
      GradedObject.Monoidal.tensorHom (𝟙 (gradedObject O F)) (mulHom O F) n ≫
        mulHom O F n
  apply GradedObject.Monoidal.tensorObj₃'_ext
  intro i j k h
  subst n
  simp only [GradedObject.Monoidal.ιTensorObj₃'_associator_hom_assoc]
  dsimp only [GradedObject.Monoidal.ιTensorObj₃', GradedObject.Monoidal.ιTensorObj₃]
  simp only [Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc,
    GradedObject.categoryOfGradedObjects_id, ι_mulHom, eqToHom_refl, Category.comp_id,
    tensorHom_id, id_tensorHom, ← comp_whiskerRight_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ι_mulHom]
  rw [← cancel_mono (eqToHom (congrArg (sheaf O F) (Nat.add_assoc i j k)))]
  simpa only [gradedMul, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id] using
    (mul_assoc O F i j k).symm

/-- The assembled symmetric-power multiplication commutes with the graded braiding. -/
theorem mulHom_braiding (F : ringedSiteModuleCategory J O) :
    (β_ (gradedObject O F) (gradedObject O F)).hom ≫ mulHom O F =
      mulHom O F := by
  funext n
  apply GradedObject.Monoidal.tensorObj_ext
  intro i j h
  subst n
  change GradedObject.Monoidal.ιTensorObj (gradedObject O F) (gradedObject O F)
      i j (i + j) _ ≫ (GradedObject.Monoidal.braiding
        (gradedObject O F) (gradedObject O F)).hom (i + j) ≫ mulHom O F (i + j) =
    GradedObject.Monoidal.ιTensorObj (gradedObject O F) (gradedObject O F)
      i j (i + j) _ ≫ mulHom O F (i + j)
  dsimp [GradedObject.Monoidal.braiding]
  rw [GradedObject.Monoidal.ι_tensorObjDesc_assoc]
  rw [Category.assoc, ι_mulHom, ι_mulHom]
  dsimp only [gradedObject, gradedMul]
  rw [← Category.assoc, mul_braiding O F i j]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The canonical monoid-object structure on the naturally graded symmetric powers. -/
@[stacks 01CF "graded symmetric monoid object", implicit_reducible]
noncomputable def monObj (F : ringedSiteModuleCategory J O) :
    MonObj (gradedObject O F) :=
  GradedObject.Monoidal.monObj (gradedObject O F) (gradedOne O F) (gradedMul O F)
    (oneHom_mulHom O F) (mulHom_oneHom O F) (mulHom_assoc O F)

/-- The explicit commutativity structure for the canonical symmetric-power monoid object. -/
@[stacks 01CF "commutativity structure of the graded symmetric monoid"]
theorem isCommMonObj (F : ringedSiteModuleCategory J O) :
    @IsCommMonObj _ _ _ _ (gradedObject O F) (monObj O F) := by
  letI : MonObj (gradedObject O F) := monObj O F
  constructor
  exact mulHom_braiding O F

/-- The symmetric algebra bundled in Mathlib's category of commutative monoid objects. -/
@[stacks 01CF "bundled graded symmetric algebra", implicit_reducible]
noncomputable def commMon (F : ringedSiteModuleCategory J O) :
    CommMon (GradedObject ℕ (ringedSiteModuleCategory J O)) :=
  @CommMon.mk _ _ _ _ (gradedObject O F) (monObj O F)
    (isCommMonObj O F)

/-- The underlying monoid object of the bundled graded symmetric algebra. -/
@[implicit_reducible]
noncomputable def mon (F : ringedSiteModuleCategory J O) :
    Mon (GradedObject ℕ (ringedSiteModuleCategory J O)) :=
  (commMon O F).toMon

/-- The underlying graded object of the bundled symmetric algebra is its symmetric-power family. -/
@[simp]
theorem mon_X (F : ringedSiteModuleCategory J O) :
    (mon O F).X = gradedObject O F := rfl

/-- The bundled symmetric-algebra unit is the unit assembled from degree zero. -/
@[simp]
theorem mon_one (F : ringedSiteModuleCategory J O) :
    η[(mon O F).X] = oneHom O F := rfl

/-- The bundled symmetric-algebra multiplication is assembled from homogeneous products. -/
@[simp]
theorem mon_mul (F : ringedSiteModuleCategory J O) :
    μ[(mon O F).X] = mulHom O F := rfl

/-- On degrees `(n, m)`, bundled symmetric multiplication is the fixed-degree product. -/
@[reassoc (attr := simp)]
theorem ι_mon_mul_add (F : ringedSiteModuleCategory J O) (n m : ℕ) :
    GradedObject.Monoidal.ιTensorObj (gradedObject O F) (gradedObject O F)
        n m (n + m) rfl ≫ μ[(mon O F).X] (n + m) = gradedMul O F n m := by
  change GradedObject.Monoidal.ιTensorObj (gradedObject O F) (gradedObject O F)
      n m (n + m) rfl ≫ mulHom O F (n + m) = gradedMul O F n m
  exact ι_mulHom O F n m (n + m) rfl

/-- The morphism of graded symmetric-power objects induced by a module-sheaf morphism. -/
noncomputable def mapHom {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) :
    gradedObject O F ⟶ gradedObject O G :=
  fun n ↦ map O f n

/-- The degree-`n` component of the induced graded symmetric-power morphism. -/
@[simp]
theorem mapHom_apply {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) (n : ℕ) :
    mapHom O f n = map O f n := rfl

/-- The induced graded symmetric-power morphism preserves identity morphisms. -/
theorem mapHom_id (F : ringedSiteModuleCategory J O) :
    mapHom O (𝟙 F) = 𝟙 (gradedObject O F) := by
  funext n
  exact (functor O n).map_id F

/-- The induced graded symmetric-power morphism preserves composition. -/
theorem mapHom_comp {F G H : ringedSiteModuleCategory J O}
    (f : F ⟶ G) (g : G ⟶ H) :
    mapHom O (f ≫ g) = mapHom O f ≫ mapHom O g := by
  funext n
  exact (functor O n).map_comp f g

/-- Symmetric powers as a functor to naturally graded module sheaves. -/
@[stacks 01CF "graded symmetric-power functor"]
noncomputable def gradedObjectFunctor :
    ringedSiteModuleCategory J O ⥤ GradedObject ℕ (ringedSiteModuleCategory J O) where
  obj := gradedObject O
  map := mapHom O
  map_id := mapHom_id O
  map_comp := mapHom_comp O

/-- The induced graded symmetric-power morphism preserves the assembled unit. -/
theorem mapHom_one {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) :
    oneHom O F ≫ mapHom O f = oneHom O G := by
  apply GradedObject.hom_ext
  intro n
  by_cases hn : n = 0
  · subst n
    change oneHom O F 0 ≫ mapHom O f 0 = oneHom O G 0
    rw [oneHom_zero, oneHom_zero]
    simp only [gradedOne, mapHom_apply, Category.assoc, one_naturality]
  · exact (GradedObject.Monoidal.isInitialTensorUnitApply n hn).hom_ext _ _

/-- The induced graded symmetric-power morphism preserves the assembled multiplication. -/
theorem mapHom_mul {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) :
    mulHom O F ≫ mapHom O f =
      (mapHom O f ⊗ₘ mapHom O f) ≫ mulHom O G := by
  apply GradedObject.hom_ext
  intro n
  change mulHom O F n ≫ mapHom O f n =
    GradedObject.Monoidal.tensorHom (mapHom O f) (mapHom O f) n ≫ mulHom O G n
  apply GradedObject.Monoidal.tensorObj_ext
  intro i j h
  subst n
  simpa only [Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc,
    ι_mulHom, ι_mulHom_assoc,
    eqToHom_refl, Category.comp_id, Category.id_comp, mapHom_apply, gradedMul,
    gradedObject] using
    (mul_naturality O f i j).symm

/-- The monoid-object morphism induced by a module-sheaf morphism. -/
noncomputable def monMap {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) :
    mon O F ⟶ mon O G :=
  Mon.Hom.mk' (mapHom O f) (mapHom_one O f) (mapHom_mul O f)

/-- The degree-`n` component of the underlying symmetric-algebra monoid map. -/
@[simp]
theorem monMap_hom_apply
    {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) (n : ℕ) :
    (monMap O f).hom n = map O f n := rfl

/-- The symmetric-algebra monoid map associated to an identity is the identity. -/
theorem monMap_id (F : ringedSiteModuleCategory J O) :
    monMap O (𝟙 F) = 𝟙 (mon O F) := by
  apply Mon.Hom.ext
  exact mapHom_id O F

/-- Symmetric-algebra monoid maps preserve composition. -/
theorem monMap_comp {F G H : ringedSiteModuleCategory J O}
    (f : F ⟶ G) (g : G ⟶ H) :
    monMap O (f ≫ g) = monMap O f ≫ monMap O g := by
  apply Mon.Hom.ext
  exact mapHom_comp O f g

/-- The symmetric algebra functor viewed in graded monoid objects. -/
noncomputable def monFunctor :
    ringedSiteModuleCategory J O ⥤ Mon (GradedObject ℕ (ringedSiteModuleCategory J O)) where
  obj := mon O
  map := monMap O
  map_id := monMap_id O
  map_comp := monMap_comp O

/-- The commutative-monoid morphism induced by a module-sheaf morphism. -/
noncomputable def commMonMap {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) :
    commMon O F ⟶ commMon O G :=
  CommMon.homMk (monMap O f)

/-- The degree-`n` component of the underlying commutative symmetric-algebra map. -/
@[simp]
theorem commMonMap_hom_apply
    {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) (n : ℕ) :
    (commMonMap O f).hom.hom n = map O f n := rfl

/-- The symmetric-algebra commutative-monoid map of an identity is the identity. -/
theorem commMonMap_id (F : ringedSiteModuleCategory J O) :
    commMonMap O (𝟙 F) = 𝟙 (commMon O F) := by
  apply CommMon.hom_ext _ _
  exact mapHom_id O F

/-- Symmetric-algebra commutative-monoid maps preserve composition. -/
theorem commMonMap_comp {F G H : ringedSiteModuleCategory J O}
    (f : F ⟶ G) (g : G ⟶ H) :
    commMonMap O (f ≫ g) = commMonMap O f ≫ commMonMap O g := by
  apply CommMon.hom_ext _ _
  exact mapHom_comp O f g

/-- The canonical symmetric-algebra functor to graded commutative monoid objects. -/
@[stacks 01CF "graded symmetric-algebra commutative-monoid functor"]
noncomputable def commMonFunctor :
    ringedSiteModuleCategory J O ⥤ CommMon (GradedObject ℕ (ringedSiteModuleCategory J O)) where
  obj := commMon O
  map := commMonMap O
  map_id := commMonMap_id O
  map_comp := commMonMap_comp O

/-- Forgetting commutativity from the symmetric-algebra functor gives its monoid functor. -/
theorem commMonFunctor_comp_forget₂Mon :
    commMonFunctor O ⋙
      CommMon.forget₂Mon (GradedObject ℕ (ringedSiteModuleCategory J O)) =
        monFunctor O := rfl

/-- Forgetting multiplication from the symmetric-algebra monoid functor gives symmetric powers. -/
theorem monFunctor_comp_forget :
    monFunctor O ⋙ Mon.forget (GradedObject ℕ (ringedSiteModuleCategory J O)) =
      gradedObjectFunctor O := rfl

/-- Forgetting all algebra structure from the symmetric algebra gives graded symmetric powers. -/
theorem commMonFunctor_comp_forget :
    commMonFunctor O ⋙ CommMon.forget (GradedObject ℕ (ringedSiteModuleCategory J O)) =
      gradedObjectFunctor O := rfl

end SheafOfModules.RingedSite.SymmetricPower
