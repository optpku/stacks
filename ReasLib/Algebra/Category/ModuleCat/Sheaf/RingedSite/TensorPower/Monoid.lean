module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.TensorPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.NatMonoidal
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The graded tensor algebra as a monoid object

Tensor powers, their concatenation maps, and the degree-zero unit assemble into a canonical
monoid object in Mathlib's category of naturally graded module sheaves.  The construction is
functorial in the module sheaf and retains an independent coefficient universe.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonObj

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.TensorPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (O : Sheaf J CommRingCat.{w})

/-- The naturally graded object whose degree `n` is the tensor-power sheaf
`SheafOfModules.RingedSite.TensorPower.sheaf O F n`. -/
@[stacks 01CF "graded object of tensor powers"]
noncomputable abbrev gradedObject
    (F : ringedSiteModuleCategory.{u, v, w, w} J O) :
    GradedObject ℕ (ringedSiteModuleCategory.{u, v, w, w} J O) :=
  sheaf O F

/-- The homogeneous degree-zero unit of the graded tensor-power object. -/
@[stacks 01CF "unit of the graded tensor monoid"]
noncomputable def gradedOne
    (F : ringedSiteModuleCategory.{u, v, w, w} J O) :
    𝟙_ (ringedSiteModuleCategory.{u, v, w, w} J O) ⟶ gradedObject O F 0 :=
  (unitIsoTensorUnit (J := J) (𝒪 := O)).inv ≫ one O F

/-- Multiplication between two homogeneous components of the graded tensor-power object. -/
@[stacks 01CF "homogeneous multiplication of the graded tensor monoid"]
noncomputable def gradedMul
    (F : ringedSiteModuleCategory.{u, v, w, w} J O) (n m : ℕ) :
    MonoidalCategory.tensorObj (gradedObject O F n) (gradedObject O F m) ⟶
      gradedObject O F (n + m) :=
  mul O F n m

/-- The assembled unit morphism of the naturally graded tensor-power object. -/
noncomputable def oneHom
    (F : ringedSiteModuleCategory.{u, v, w, w} J O) :
    𝟙_ (GradedObject ℕ (ringedSiteModuleCategory.{u, v, w, w} J O)) ⟶
      gradedObject O F :=
  GradedObject.Monoidal.oneHom (gradedObject O F) (gradedOne O F)

/-- The assembled multiplication morphism of the naturally graded tensor-power object. -/
noncomputable def mulHom
    (F : ringedSiteModuleCategory.{u, v, w, w} J O) :
    gradedObject O F ⊗ gradedObject O F ⟶ gradedObject O F :=
  GradedObject.Monoidal.mulHom (gradedObject O F) (gradedMul O F)

/-- The assembled tensor-power unit is a left identity. -/
theorem oneHom_mulHom
    (F : ringedSiteModuleCategory.{u, v, w, w} J O) :
    oneHom O F ▷ gradedObject O F ≫ mulHom O F =
      (λ_ (gradedObject O F)).hom := by
  apply (cancel_epi (λ_ (gradedObject O F)).inv).1
  rw [Iso.inv_hom_id]
  funext n
  change (GradedObject.Monoidal.leftUnitor (gradedObject O F)).inv n ≫
    GradedObject.Monoidal.tensorHom (oneHom O F) (𝟙 (gradedObject O F)) n ≫
      mulHom O F n = 𝟙 _
  rw [GradedObject.Monoidal.leftUnitor_inv_apply]
  simp only [Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc]
  change (λ_ (sheaf O F n)).inv ≫
    GradedObject.Monoidal.tensorUnit₀.inv ▷ sheaf O F n ≫
      (oneHom O F 0 ⊗ₘ 𝟙 (sheaf O F n)) ≫
        GradedObject.Monoidal.ιTensorObj (gradedObject O F) (gradedObject O F)
          0 n n (Nat.zero_add n) ≫ mulHom O F n = 𝟙 _
  rw [show oneHom O F 0 = GradedObject.Monoidal.tensorUnit₀.hom ≫ gradedOne O F from
    by
      simp [oneHom, GradedObject.Monoidal.oneHom,
        GradedObject.Monoidal.tensorUnit₀]]
  simp only [mulHom, GradedObject.Monoidal.mulHom,
    GradedObject.Monoidal.ι_tensorObjDesc, tensorHom_id,
    comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
  change (λ_ (sheaf O F n)).inv ≫
    ((unitIsoTensorUnit (J := J) (𝒪 := O)).inv ≫ one O F) ▷ sheaf O F n ≫
      mul O F 0 n ≫ eqToHom (congrArg (sheaf O F) (Nat.zero_add n)) = 𝟙 _
  simp only [comp_whiskerRight, Category.assoc]
  rw [← one_mul]
  exact (λ_ (sheaf O F n)).inv_hom_id

/-- The assembled tensor-power unit is a right identity. -/
theorem mulHom_oneHom
    (F : ringedSiteModuleCategory.{u, v, w, w} J O) :
    gradedObject O F ◁ oneHom O F ≫ mulHom O F =
      (ρ_ (gradedObject O F)).hom := by
  apply (cancel_epi (ρ_ (gradedObject O F)).inv).1
  rw [Iso.inv_hom_id]
  funext n
  change (GradedObject.Monoidal.rightUnitor (gradedObject O F)).inv n ≫
    GradedObject.Monoidal.tensorHom (𝟙 (gradedObject O F)) (oneHom O F) n ≫
      mulHom O F n = 𝟙 _
  rw [GradedObject.Monoidal.rightUnitor_inv_apply]
  simp only [Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc]
  rw [show oneHom O F 0 = GradedObject.Monoidal.tensorUnit₀.hom ≫ gradedOne O F from
    by
      simp [oneHom, GradedObject.Monoidal.oneHom,
        GradedObject.Monoidal.tensorUnit₀]]
  change (ρ_ (sheaf O F n)).inv ≫
    sheaf O F n ◁ GradedObject.Monoidal.tensorUnit₀.inv ≫
      (𝟙 (sheaf O F n) ⊗ₘ (GradedObject.Monoidal.tensorUnit₀.hom ≫ gradedOne O F)) ≫
        GradedObject.Monoidal.ιTensorObj (gradedObject O F) (gradedObject O F)
          n 0 n (Nat.add_zero n) ≫ mulHom O F n = 𝟙 _
  simp only [mulHom, GradedObject.Monoidal.mulHom,
    GradedObject.Monoidal.ι_tensorObjDesc, id_tensorHom,
    whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc]
  change (ρ_ (sheaf O F n)).inv ≫
    sheaf O F n ◁ ((unitIsoTensorUnit (J := J) (𝒪 := O)).inv ≫ one O F) ≫
      mul O F n 0 ≫ eqToHom (congrArg (sheaf O F) (Nat.add_zero n)) = 𝟙 _
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← mul_one]
  exact (ρ_ (sheaf O F n)).inv_hom_id

/-- The assembled tensor-power multiplication is associative. -/
theorem mulHom_assoc
    (F : ringedSiteModuleCategory.{u, v, w, w} J O) :
    (mulHom O F ▷ gradedObject O F) ≫ mulHom O F =
      (α_ (gradedObject O F) (gradedObject O F) (gradedObject O F)).hom ≫
        (gradedObject O F ◁ mulHom O F) ≫ mulHom O F := by
  funext d
  apply GradedObject.Monoidal.tensorObj₃'_ext
  intro n m k h
  subst d
  change GradedObject.Monoidal.ιTensorObj₃'
      (gradedObject O F) (gradedObject O F) (gradedObject O F)
      n m k (n + m + k) rfl ≫
      GradedObject.Monoidal.tensorHom (mulHom O F) (𝟙 (gradedObject O F))
        (n + m + k) ≫ mulHom O F (n + m + k) =
    GradedObject.Monoidal.ιTensorObj₃'
      (gradedObject O F) (gradedObject O F) (gradedObject O F)
      n m k (n + m + k) rfl ≫
      (GradedObject.Monoidal.associator
        (gradedObject O F) (gradedObject O F) (gradedObject O F)).hom
        (n + m + k) ≫
      GradedObject.Monoidal.tensorHom (𝟙 (gradedObject O F)) (mulHom O F)
        (n + m + k) ≫ mulHom O F (n + m + k)
  rw [GradedObject.Monoidal.ιTensorObj₃'_associator_hom_assoc]
  simp only [GradedObject.Monoidal.ιTensorObj₃',
    GradedObject.Monoidal.ιTensorObj₃, Category.assoc,
    GradedObject.Monoidal.ι_tensorHom_assoc]
  change GradedObject.Monoidal.ιTensorObj (gradedObject O F) (gradedObject O F)
      n m (n + m) rfl ▷ sheaf O F k ≫
      (mulHom O F (n + m) ⊗ₘ 𝟙 (sheaf O F k)) ≫
      GradedObject.Monoidal.ιTensorObj (gradedObject O F) (gradedObject O F)
        (n + m) k (n + m + k) rfl ≫ mulHom O F (n + m + k) =
    (α_ (sheaf O F n) (sheaf O F m) (sheaf O F k)).hom ≫
      sheaf O F n ◁ GradedObject.Monoidal.ιTensorObj
        (gradedObject O F) (gradedObject O F) m k (m + k) rfl ≫
      (𝟙 (sheaf O F n) ⊗ₘ mulHom O F (m + k)) ≫
      GradedObject.Monoidal.ιTensorObj (gradedObject O F) (gradedObject O F)
        n (m + k) (n + m + k) (Nat.add_assoc n m k).symm ≫
      mulHom O F (n + m + k)
  simp only [tensorHom_id, id_tensorHom]
  rw [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]
  simp only [mulHom, GradedObject.Monoidal.mulHom,
    GradedObject.Monoidal.ι_tensorObjDesc, eqToHom_refl,
    Category.comp_id, gradedMul]
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using
    congrArg (fun f ↦ f ≫ eqToHom
      (congrArg (sheaf O F) (Nat.add_assoc n m k).symm)) (mul_assoc O F n m k).symm

/-- The canonical monoid-object structure on the naturally graded tensor powers. -/
@[stacks 01CF "graded tensor monoid object", implicit_reducible]
noncomputable def monObj
    (F : ringedSiteModuleCategory.{u, v, w, w} J O) :
    MonObj (gradedObject O F) :=
  GradedObject.Monoidal.monObj (gradedObject O F) (gradedOne O F) (gradedMul O F)
    (oneHom_mulHom O F) (mulHom_oneHom O F) (mulHom_assoc O F)

/-- The tensor algebra bundled in Mathlib's category of graded monoid objects. -/
@[stacks 01CF "bundled graded tensor algebra", implicit_reducible]
noncomputable def mon
    (F : ringedSiteModuleCategory.{u, v, w, w} J O) :
    Mon (GradedObject ℕ (ringedSiteModuleCategory.{u, v, w, w} J O)) :=
  GradedObject.Monoidal.mon (gradedObject O F) (gradedOne O F) (gradedMul O F)
    (oneHom_mulHom O F) (mulHom_oneHom O F) (mulHom_assoc O F)

/-- The underlying graded object of the bundled tensor algebra is its tensor-power family. -/
@[simp]
theorem mon_X
    (F : ringedSiteModuleCategory.{u, v, w, w} J O) :
    (mon O F).X = gradedObject O F := rfl

/-- The bundled tensor-algebra unit is the unit assembled from degree zero. -/
@[simp]
theorem mon_one
    (F : ringedSiteModuleCategory.{u, v, w, w} J O) :
    η[(mon O F).X] = oneHom O F := rfl

/-- The bundled tensor-algebra multiplication is assembled from homogeneous concatenation. -/
@[simp]
theorem mon_mul
    (F : ringedSiteModuleCategory.{u, v, w, w} J O) :
    μ[(mon O F).X] = mulHom O F := rfl

/-- On degrees `(n, m)`, bundled tensor-algebra multiplication is canonical concatenation. -/
@[reassoc (attr := simp)]
theorem ι_mon_mul_add
    (F : ringedSiteModuleCategory.{u, v, w, w} J O) (n m : ℕ) :
    GradedObject.Monoidal.ιTensorObj (gradedObject O F) (gradedObject O F)
        n m (n + m) rfl ≫ μ[(mon O F).X] (n + m) = gradedMul O F n m := by
  change GradedObject.Monoidal.ιTensorObj (gradedObject O F) (gradedObject O F)
      n m (n + m) rfl ≫
      GradedObject.Monoidal.mulHom (gradedObject O F) (gradedMul O F) (n + m) =
    gradedMul O F n m
  simp only [GradedObject.Monoidal.mulHom,
    GradedObject.Monoidal.ι_tensorObjDesc, eqToHom_refl, Category.comp_id]

/-- The morphism of graded tensor-power objects induced by a module-sheaf morphism. -/
@[stacks 01CF "map of graded tensor-power objects"]
noncomputable def mapHom
    {F G : ringedSiteModuleCategory.{u, v, w, w} J O} (f : F ⟶ G) :
    gradedObject O F ⟶ gradedObject O G :=
  fun n ↦ map O f n

/-- The degree-`n` component of the induced graded tensor-power morphism. -/
@[simp, stacks 01CF "component of a graded tensor-power map"]
theorem mapHom_apply
    {F G : ringedSiteModuleCategory.{u, v, w, w} J O} (f : F ⟶ G) (n : ℕ) :
    mapHom O f n = map O f n := rfl

/-- The induced graded tensor-power morphism preserves identity morphisms. -/
@[stacks 01CF "identity law for graded tensor-power maps"]
theorem mapHom_id
    (F : ringedSiteModuleCategory.{u, v, w, w} J O) :
    mapHom O (𝟙 F) = 𝟙 (gradedObject O F) := by
  funext n
  exact (functor O n).map_id F

/-- The induced graded tensor-power morphism preserves composition. -/
@[stacks 01CF "composition law for graded tensor-power maps"]
theorem mapHom_comp
    {F G H : ringedSiteModuleCategory.{u, v, w, w} J O}
    (f : F ⟶ G) (g : G ⟶ H) :
    mapHom O (f ≫ g) = mapHom O f ≫ mapHom O g := by
  funext n
  exact (functor O n).map_comp f g

/-- Tensor powers as a functor to naturally graded module sheaves. -/
@[stacks 01CF "graded tensor-power functor"]
noncomputable def gradedObjectFunctor :
    ringedSiteModuleCategory.{u, v, w, w} J O ⥤
      GradedObject ℕ (ringedSiteModuleCategory.{u, v, w, w} J O) where
  obj := gradedObject O
  map := mapHom O
  map_id := mapHom_id O
  map_comp := mapHom_comp O

/-- The induced graded tensor-power morphism preserves the assembled unit. -/
@[stacks 01CF "unit preservation for graded tensor-power maps"]
theorem mapHom_one
    {F G : ringedSiteModuleCategory.{u, v, w, w} J O} (f : F ⟶ G) :
    oneHom O F ≫ mapHom O f = oneHom O G := by
  funext n
  by_cases h : n = 0
  · subst n
    change oneHom O F 0 ≫ 𝟙 _ = oneHom O G 0
    rw [Category.comp_id]
    rfl
  · change GradedObject.Monoidal.oneHom (gradedObject O F) (gradedOne O F) n ≫
      mapHom O f n = GradedObject.Monoidal.oneHom (gradedObject O G) (gradedOne O G) n
    simp only [GradedObject.Monoidal.oneHom, dif_neg h]
    exact (GradedObject.Monoidal.isInitialTensorUnitApply n h).hom_ext _ _

/-- The induced graded tensor-power morphism preserves the assembled multiplication. -/
@[stacks 01CF "multiplication preservation for graded tensor-power maps"]
theorem mapHom_mul
    {F G : ringedSiteModuleCategory.{u, v, w, w} J O} (f : F ⟶ G) :
    mulHom O F ≫ mapHom O f =
      (mapHom O f ⊗ₘ mapHom O f) ≫ mulHom O G := by
  funext d
  apply GradedObject.Monoidal.tensorObj_ext
  intro n m h
  subst d
  change GradedObject.Monoidal.ιTensorObj (gradedObject O F) (gradedObject O F)
      n m (n + m) rfl ≫ (mulHom O F (n + m) ≫ mapHom O f (n + m)) =
    GradedObject.Monoidal.ιTensorObj (gradedObject O F) (gradedObject O F)
      n m (n + m) rfl ≫
      GradedObject.Monoidal.tensorHom (mapHom O f) (mapHom O f) (n + m) ≫
        mulHom O G (n + m)
  simp only [mulHom, GradedObject.Monoidal.mulHom,
    GradedObject.Monoidal.ι_tensorObjDesc_assoc,
    GradedObject.Monoidal.ι_tensorObjDesc,
    GradedObject.Monoidal.ι_tensorHom_assoc, eqToHom_refl, Category.comp_id]
  exact (mul_naturality O f n m).symm

/-- The monoid-object morphism induced by a module-sheaf morphism. -/
@[stacks 01CF "map of graded tensor-algebra monoid objects"]
noncomputable def monMap
    {F G : ringedSiteModuleCategory.{u, v, w, w} J O} (f : F ⟶ G) :
    mon O F ⟶ mon O G :=
  Mon.Hom.mk' (mapHom O f) (mapHom_one O f) (mapHom_mul O f)

/-- The degree-`n` component of the underlying morphism of a tensor-algebra map. -/
@[simp, stacks 01CF "component of a graded tensor-algebra map"]
theorem monMap_hom_apply
    {F G : ringedSiteModuleCategory.{u, v, w, w} J O} (f : F ⟶ G) (n : ℕ) :
    (monMap O f).hom n = map O f n := rfl

/-- The tensor-algebra monoid map associated to an identity is the identity. -/
@[stacks 01CF "identity law for graded tensor-algebra maps"]
theorem monMap_id
    (F : ringedSiteModuleCategory.{u, v, w, w} J O) :
    monMap O (𝟙 F) = 𝟙 (mon O F) := by
  apply Mon.Hom.ext
  exact mapHom_id O F

/-- Tensor-algebra monoid maps preserve composition. -/
@[stacks 01CF "composition law for graded tensor-algebra maps"]
theorem monMap_comp
    {F G H : ringedSiteModuleCategory.{u, v, w, w} J O}
    (f : F ⟶ G) (g : G ⟶ H) :
    monMap O (f ≫ g) = monMap O f ≫ monMap O g := by
  apply Mon.Hom.ext
  exact mapHom_comp O f g

/-- The canonical tensor-algebra functor to graded monoid objects. -/
@[stacks 01CF "graded tensor-algebra monoid functor"]
noncomputable def monFunctor :
    ringedSiteModuleCategory.{u, v, w, w} J O ⥤
      Mon (GradedObject ℕ (ringedSiteModuleCategory.{u, v, w, w} J O)) where
  obj := mon O
  map := monMap O
  map_id := monMap_id O
  map_comp := monMap_comp O

/-- Forgetting multiplication from the tensor-algebra functor recovers graded tensor powers. -/
@[stacks 01CF "underlying graded-object functor of the tensor algebra"]
theorem monFunctor_comp_forget :
    monFunctor O ⋙ Mon.forget
      (GradedObject ℕ (ringedSiteModuleCategory.{u, v, w, w} J O)) =
        gradedObjectFunctor O := rfl

end SheafOfModules.RingedSite.TensorPower
