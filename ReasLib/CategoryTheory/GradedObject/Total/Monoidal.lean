module

public import Mathlib.CategoryTheory.GradedObject.Braiding
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import ReasLib.CategoryTheory.GradedObject.Total.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# The total functor as a monoidal functor

The coproduct of the homogeneous pieces of a naturally graded object is its total object.  This
file records the canonical unit and tensor comparison isomorphisms explicitly, then equips the
total functor with the corresponding monoidal and braided structures.  Consequently Mathlib's
`Functor.mapMon` and `Functor.mapCommMon` apply directly to graded monoid objects.
-/

@[expose] public section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe w v u

namespace CategoryTheory.GradedObject.Total

section Unit

variable {I : Type w} [AddMonoid I] [DecidableEq I]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [HasInitial C] [HasCoproductsOfShape I C]

/-- The tensor unit maps to the total object of the graded tensor unit through its degree-zero
summand. -/
noncomputable def unitHom :
    𝟙_ C ⟶ ∐ fun i : I ↦ (Monoidal.tensorUnit : GradedObject I C) i :=
  Monoidal.tensorUnit₀.inv ≫ Sigma.ι _ 0

/-- Collapse the total object of the graded tensor unit onto its unique noninitial summand. -/
noncomputable def unitInv :
    (∐ fun i : I ↦ (Monoidal.tensorUnit : GradedObject I C) i) ⟶ 𝟙_ C :=
  Sigma.desc fun i ↦
    if h : i = 0 then
      (singleObjApplyIsoOfEq 0 (𝟙_ C) i h).hom
    else
      (Monoidal.isInitialTensorUnitApply i h).to (𝟙_ C)

/-- The total object of the graded tensor unit is canonically the tensor unit. -/
@[stacks 01CF "total functor unit isomorphism"]
noncomputable def unitIso :
    𝟙_ C ≅ (functor (I := I) (C := C)).obj
      (Monoidal.tensorUnit : GradedObject I C) where
  hom := unitHom
  inv := unitInv
  hom_inv_id := by
    simp only [unitHom, unitInv, Category.assoc]
    rw (config := { transparency := .all }) [Sigma.ι_desc, dif_pos rfl]
    exact (Monoidal.tensorUnit₀ (I := I) (C := C)).inv_hom_id
  inv_hom_id := by
    apply Sigma.hom_ext
    intro i
    by_cases h : i = 0
    · subst i
      simp only [unitHom, unitInv, Category.assoc, Category.comp_id]
      rw (config := { transparency := .all }) [Sigma.ι_desc_assoc, dif_pos rfl]
      rw (config := { transparency := .all }) [Category.comp_id, Iso.hom_inv_id_assoc]
    · exact (Monoidal.isInitialTensorUnitApply i h).hom_ext _ _

/-- The forward unit comparison is the inclusion of degree zero. -/
theorem unitIso_hom :
    (unitIso (I := I) (C := C)).hom =
      Monoidal.tensorUnit₀.inv ≫ Sigma.ι _ 0 := rfl

end Unit

section Tensor

variable {I : Type w} [AddMonoid I]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [HasCoproductsOfShape I C]
variable [∀ Z : C, PreservesColimitsOfShape (Discrete I) ((curriedTensor C).obj Z)]
variable [∀ Z : C, PreservesColimitsOfShape (Discrete I) ((curriedTensor C).flip.obj Z)]

/-- Distribute the tensor product of two total objects over both coproducts and include each
homogeneous product into its total degree. -/
noncomputable def tensorHom (X Y : GradedObject I C) [HasTensor X Y] :
    ((functor (I := I) (C := C)).obj X ⊗
        (functor (I := I) (C := C)).obj Y) ⟶
      (functor (I := I) (C := C)).obj (Monoidal.tensorObj X Y) :=
  (PreservesCoproduct.iso ((curriedTensor C).flip.obj (∐ Y)) X).hom ≫
    Limits.Sigma.map (fun i ↦
      (PreservesCoproduct.iso ((curriedTensor C).obj (X i)) Y).hom) ≫
    Sigma.desc fun i ↦
      Sigma.desc fun j ↦
        Monoidal.ιTensorObj X Y i j (i + j) rfl ≫ Sigma.ι _ (i + j)

/-- Project a total graded tensor product to homogeneous pairs and include both entries in their
respective total objects. -/
noncomputable def tensorInv (X Y : GradedObject I C) [HasTensor X Y] :
    (functor (I := I) (C := C)).obj (Monoidal.tensorObj X Y) ⟶
      (functor (I := I) (C := C)).obj X ⊗
        (functor (I := I) (C := C)).obj Y :=
  Sigma.desc fun _ ↦
    Monoidal.tensorObjDesc fun i j _ ↦ Sigma.ι X i ⊗ₘ Sigma.ι Y j

/-- The tensor comparison on a pair of homogeneous inclusions. -/
@[reassoc]
theorem ι_tensorHom (X Y : GradedObject I C) [HasTensor X Y] (i j : I) :
    (Sigma.ι X i ⊗ₘ Sigma.ι Y j) ≫ tensorHom X Y =
      Monoidal.ιTensorObj X Y i j (i + j) rfl ≫ Sigma.ι _ (i + j) := by
  let F := (curriedTensor C).flip.obj (∐ Y)
  let G := (curriedTensor C).obj (X i)
  have hi : F.map (Sigma.ι X i) ≫ (PreservesCoproduct.iso F X).hom =
      Sigma.ι (fun k ↦ F.obj (X k)) i := by
    apply (cancel_mono (PreservesCoproduct.iso F X).inv).mp
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
  have hj : G.map (Sigma.ι Y j) ≫ (PreservesCoproduct.iso G Y).hom =
      Sigma.ι (fun k ↦ G.obj (Y k)) j := by
    apply (cancel_mono (PreservesCoproduct.iso G Y).inv).mp
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
  simp only [tensorHom, tensorHom_def', Category.assoc]
  change G.map (Sigma.ι Y j) ≫ F.map (Sigma.ι X i) ≫ _ = _
  rw (config := { transparency := .all }) [← Category.assoc (F.map _), hi]
  simp only [Sigma.ι_map_assoc, Sigma.ι_desc]
  rw (config := { transparency := .all }) [← Category.assoc, hj, Sigma.ι_desc]

omit [∀ Z : C, PreservesColimitsOfShape (Discrete I) ((curriedTensor C).obj Z)]
    [∀ Z : C, PreservesColimitsOfShape (Discrete I) ((curriedTensor C).flip.obj Z)] in
/-- The inverse tensor comparison on each homogeneous tensor summand. -/
@[reassoc]
theorem ι_tensorInv (X Y : GradedObject I C) [HasTensor X Y]
    (i j n : I) (h : i + j = n) :
    Monoidal.ιTensorObj X Y i j n h ≫ Sigma.ι _ n ≫ tensorInv X Y =
      Sigma.ι X i ⊗ₘ Sigma.ι Y j := by
  simp only [tensorInv]
  rw (config := { transparency := .all }) [Sigma.ι_desc, Monoidal.ι_tensorObjDesc]

omit [AddMonoid I] in
/-- Maps from a tensor of totals are determined on pairs of homogeneous inclusions. -/
theorem tensor_ext (X Y : GradedObject I C) {Z : C}
    {f g : (∐ X) ⊗ (∐ Y) ⟶ Z}
    (h : ∀ i j, (Sigma.ι X i ⊗ₘ Sigma.ι Y j) ≫ f =
      (Sigma.ι X i ⊗ₘ Sigma.ι Y j) ≫ g) : f = g := by
  apply (cancel_epi (PreservesCoproduct.iso ((curriedTensor C).flip.obj (∐ Y)) X).inv).mp
  apply Sigma.hom_ext
  intro i
  simp only [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison_assoc]
  apply (cancel_epi (PreservesCoproduct.iso ((curriedTensor C).obj (X i)) Y).inv).mp
  apply Sigma.hom_ext
  intro j
  simp only [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison_assoc]
  change (X i ◁ Sigma.ι Y j) ≫ (Sigma.ι X i ▷ (∐ Y)) ≫ f =
    (X i ◁ Sigma.ι Y j) ≫ (Sigma.ι X i ▷ (∐ Y)) ≫ g
  simpa only [← Category.assoc, ← tensorHom_def'] using h i j

/-- Totalization carries the graded tensor product to the tensor product of total objects. -/
@[stacks 01CF "total functor tensor isomorphism"]
noncomputable def tensorIso (X Y : GradedObject I C) [HasTensor X Y] :
    (functor (I := I) (C := C)).obj X ⊗
        (functor (I := I) (C := C)).obj Y ≅
      (functor (I := I) (C := C)).obj (Monoidal.tensorObj X Y) where
  hom := tensorHom X Y
  inv := tensorInv X Y
  hom_inv_id := by
    change tensorHom X Y ≫ tensorInv X Y = 𝟙 ((∐ X) ⊗ (∐ Y))
    apply tensor_ext X Y
    intro i j
    simp only [Category.assoc, ι_tensorHom_assoc, ι_tensorInv, Category.comp_id]
  inv_hom_id := by
    change tensorInv X Y ≫ tensorHom X Y = 𝟙 (∐ (Monoidal.tensorObj X Y))
    apply Sigma.hom_ext
    intro n
    apply Monoidal.tensorObj_ext
    intro i j h
    subst n
    simp only [Category.assoc, ι_tensorInv_assoc, ι_tensorHom, Category.comp_id]

/-- On a pair of homogeneous summands, the forward tensor comparison is inclusion into total
degree `i + j`. -/
@[reassoc]
theorem ι_tensorIso_hom (X Y : GradedObject I C) [HasTensor X Y] (i j : I) :
    (Sigma.ι X i ⊗ₘ Sigma.ι Y j) ≫ (tensorIso X Y).hom =
      Monoidal.ιTensorObj X Y i j (i + j) rfl ≫ Sigma.ι _ (i + j) :=
  ι_tensorHom X Y i j

/-- The inverse tensor comparison sends every homogeneous tensor summand to the tensor of the
two coproduct inclusions. -/
@[reassoc]
theorem ι_tensorIso_inv (X Y : GradedObject I C) [HasTensor X Y]
    (i j n : I) (h : i + j = n) :
    Monoidal.ιTensorObj X Y i j n h ≫ Sigma.ι _ n ≫ (tensorIso X Y).inv =
      Sigma.ι X i ⊗ₘ Sigma.ι Y j :=
  ι_tensorInv X Y i j n h

omit [∀ Z : C, PreservesColimitsOfShape (Discrete I) ((curriedTensor C).obj Z)]
    [∀ Z : C, PreservesColimitsOfShape (Discrete I) ((curriedTensor C).flip.obj Z)] in
/-- The inverse tensor comparison is natural in both graded objects. -/
@[reassoc]
theorem tensorInv_naturality {X X' Y Y' : GradedObject I C}
    [HasTensor X Y] [HasTensor X' Y'] (f : X ⟶ X') (g : Y ⟶ Y') :
    Limits.Sigma.map (Monoidal.tensorHom f g) ≫ tensorInv X' Y' =
      tensorInv X Y ≫ (Limits.Sigma.map f ⊗ₘ Limits.Sigma.map g) := by
  apply Sigma.hom_ext
  intro n
  apply Monoidal.tensorObj_ext
  intro i j h
  simp only [Sigma.ι_map_assoc, Monoidal.ι_tensorHom_assoc, ι_tensorInv, ι_tensorInv_assoc]
  rw (config := { transparency := .all }) [MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, Sigma.ι_map, Sigma.ι_map]

end Tensor

section NatMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [HasFiniteCoproducts C]
variable [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).obj Z)]
variable [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj Z)]
variable [HasCoproductsOfShape ℕ C]
variable [∀ Z : C, PreservesColimitsOfShape (Discrete ℕ) ((curriedTensor C).obj Z)]
variable [∀ Z : C, PreservesColimitsOfShape (Discrete ℕ) ((curriedTensor C).flip.obj Z)]

/-- The inverse tensor comparison respects the associator. -/
theorem tensorInv_associativity (X Y Z : GradedObject ℕ C) :
    Limits.Sigma.map (Monoidal.associator X Y Z).hom ≫
        tensorInv X (Monoidal.tensorObj Y Z) ≫ (∐ X) ◁ tensorInv Y Z =
      tensorInv (Monoidal.tensorObj X Y) Z ≫ tensorInv X Y ▷ (∐ Z) ≫
        (α_ (∐ X) (∐ Y) (∐ Z)).hom := by
  apply Sigma.hom_ext
  intro n
  apply Monoidal.tensorObj₃'_ext
  intro i j k h
  simp only [Category.assoc, Sigma.ι_map_assoc,
    Monoidal.ιTensorObj₃'_associator_hom_assoc]
  simp only [Monoidal.ιTensorObj₃, Monoidal.ιTensorObj₃', Category.assoc,
    ι_tensorInv_assoc, whiskerLeft_comp_tensorHom_assoc,
    whiskerRight_comp_tensorHom_assoc, tensorHom_comp_whiskerLeft,
    tensorHom_comp_whiskerRight_assoc, ι_tensorInv]
  rw (config := { transparency := .all }) [whiskerLeft_comp_tensorHom, ι_tensorInv]
  exact (associator_naturality (Sigma.ι X i) (Sigma.ι Y j) (Sigma.ι Z k)).symm

omit [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).obj Z)] in
/-- The inverse tensor comparison respects the left unit. -/
theorem tensorInv_left_unitality (X : GradedObject ℕ C) :
    Limits.Sigma.map (Monoidal.leftUnitor X).inv ≫ tensorInv Monoidal.tensorUnit X =
      (λ_ (∐ X)).inv ≫ unitHom ▷ (∐ X) := by
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_map_assoc, Monoidal.leftUnitor_inv_apply]
  simp only [Category.assoc, ι_tensorInv, whiskerRight_comp_tensorHom]
  exact leftUnitor_inv_comp_tensorHom (unitHom (I := ℕ)) (Sigma.ι X i)

omit [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj Z)] in
/-- The inverse tensor comparison respects the right unit. -/
theorem tensorInv_right_unitality (X : GradedObject ℕ C) :
    Limits.Sigma.map (Monoidal.rightUnitor X).inv ≫ tensorInv X Monoidal.tensorUnit =
      (ρ_ (∐ X)).inv ≫ (∐ X) ◁ unitHom := by
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_map_assoc, Monoidal.rightUnitor_inv_apply]
  simp only [Category.assoc, ι_tensorInv, whiskerLeft_comp_tensorHom]
  exact rightUnitor_inv_comp_tensorHom (Sigma.ι X i) (unitHom (I := ℕ))

/-- The canonical coherence data making totalization of naturally graded objects monoidal. -/
@[stacks 01CF "total functor monoidal structure"]
noncomputable def coreMonoidal :
    (functor (I := ℕ) (C := C)).CoreMonoidal where
  εIso := unitIso (I := ℕ) (C := C)
  μIso := fun X Y ↦ tensorIso X Y
  μIso_hom_natural_left := by
    intro X Y f X'
    apply (cancel_epi (tensorIso X X').inv).mp
    apply (cancel_mono (tensorIso Y X').inv).mp
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
    change tensorInv X X' ≫ (Limits.Sigma.map f) ▷ (∐ X') =
      Limits.Sigma.map (Monoidal.tensorHom f (fun j ↦ 𝟙 (X' j))) ≫ tensorInv Y X'
    have h := tensorInv_naturality f (fun j ↦ 𝟙 (X' j))
    rw (config := { transparency := .all }) [Sigma.map_id, tensorHom_id] at h
    exact h.symm
  μIso_hom_natural_right := by
    intro X Y X' f
    apply (cancel_epi (tensorIso X' X).inv).mp
    apply (cancel_mono (tensorIso X' Y).inv).mp
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
    change tensorInv X' X ≫ (∐ X') ◁ (Limits.Sigma.map f) =
      Limits.Sigma.map (Monoidal.tensorHom (fun i ↦ 𝟙 (X' i)) f) ≫ tensorInv X' Y
    have h := tensorInv_naturality (fun i ↦ 𝟙 (X' i)) f
    rw (config := { transparency := .all }) [Sigma.map_id, id_tensorHom] at h
    exact h.symm
  associativity := by
    intro X Y Z
    apply (cancel_epi ((tensorIso X Y).inv ▷ (∐ Z))).mp
    apply (cancel_epi (tensorIso (Monoidal.tensorObj X Y) Z).inv).mp
    apply (cancel_mono (tensorIso X (Monoidal.tensorObj Y Z)).inv).mp
    apply (cancel_mono ((∐ X) ◁ (tensorIso Y Z).inv)).mp
    simp only [Category.assoc]
    rw (config := { transparency := .all }) [inv_hom_whiskerRight_assoc,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, Category.comp_id]
    exact tensorInv_associativity X Y Z
  left_unitality := by
    intro X
    apply (cancel_mono ((functor (I := ℕ) (C := C)).map (λ_ X).inv)).mp
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      Functor.map_id, Category.comp_id]
    apply (cancel_mono (tensorIso Monoidal.tensorUnit X).inv).mp
    simp only [Category.assoc]
    rw (config := { transparency := .all }) [Iso.hom_inv_id, Category.comp_id]
    change (λ_ (∐ X)).hom ≫ Limits.Sigma.map (Monoidal.leftUnitor X).inv ≫
      tensorInv Monoidal.tensorUnit X = unitHom ▷ (∐ X)
    rw (config := { transparency := .all }) [tensorInv_left_unitality, Iso.hom_inv_id_assoc]
  right_unitality := by
    intro X
    apply (cancel_mono ((functor (I := ℕ) (C := C)).map (ρ_ X).inv)).mp
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      Functor.map_id, Category.comp_id]
    apply (cancel_mono (tensorIso X Monoidal.tensorUnit).inv).mp
    simp only [Category.assoc]
    rw (config := { transparency := .all }) [Iso.hom_inv_id, Category.comp_id]
    change (ρ_ (∐ X)).hom ≫ Limits.Sigma.map (Monoidal.rightUnitor X).inv ≫
      tensorInv X Monoidal.tensorUnit = (∐ X) ◁ unitHom
    rw (config := { transparency := .all }) [tensorInv_right_unitality, Iso.hom_inv_id_assoc]

/-- Totalization of naturally graded objects is a monoidal functor. -/
@[stacks 01CF "total functor is monoidal", implicit_reducible]
noncomputable instance monoidal :
    (functor (I := ℕ) (C := C)).Monoidal :=
  coreMonoidal.toMonoidal

/-- Mapping graded monoids through totalization and then forgetting multiplication is the same as
forgetting first and totalizing the underlying graded object. -/
@[stacks 01CF "underlying object of a total graded monoid"]
theorem mapMon_comp_forget :
    (functor (I := ℕ) (C := C)).mapMon ⋙ Mon.forget C =
      Mon.forget (GradedObject ℕ C) ⋙ functor (I := ℕ) (C := C) := rfl

end NatMonoidal

section NatBraided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable [HasFiniteCoproducts C]
variable [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).obj Z)]
variable [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj Z)]
variable [HasCoproductsOfShape ℕ C]
variable [∀ Z : C, PreservesColimitsOfShape (Discrete ℕ) ((curriedTensor C).obj Z)]
variable [∀ Z : C, PreservesColimitsOfShape (Discrete ℕ) ((curriedTensor C).flip.obj Z)]

/-- For the unsigned braiding, totalization preserves the braiding and hence transports
commutative graded monoid objects to commutative monoid objects. -/
@[stacks 01CF "total functor preserves the unsigned braiding", implicit_reducible]
noncomputable instance braided :
    (functor (I := ℕ) (C := C)).Braided where
  braided := by
    intro X Y
    apply (cancel_mono (tensorIso Y X).inv).mp
    simp only [Category.assoc]
    change (tensorIso X Y).hom ≫ Limits.Sigma.map (Monoidal.braiding X Y).hom ≫
        (tensorIso Y X).inv =
      (β_ (∐ X) (∐ Y)).hom ≫ (tensorIso Y X).hom ≫ (tensorIso Y X).inv
    rw [Iso.hom_inv_id, Category.comp_id]
    apply tensor_ext X Y
    intro i j
    simp only [Category.assoc, ι_tensorIso_hom_assoc, Sigma.ι_map_assoc]
    simp [Monoidal.braiding, Category.assoc, ι_tensorIso_inv]

/-- Mapping graded commutative monoids through totalization and forgetting is totalization of the
underlying graded object. -/
@[stacks 01CF "underlying object of a total graded commutative monoid"]
theorem mapCommMon_comp_forget :
    (functor (I := ℕ) (C := C)).mapCommMon ⋙ CommMon.forget C =
      CommMon.forget (GradedObject ℕ C) ⋙ functor (I := ℕ) (C := C) := rfl

end NatBraided

end CategoryTheory.GradedObject.Total
